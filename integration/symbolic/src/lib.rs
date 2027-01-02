#[derive(Clone, Debug, PartialEq)]
pub enum Expr {
    Const(u64),
    State(usize),
    Input,
    Add(Box<Expr>, Box<Expr>),
    Sub(Box<Expr>, Box<Expr>),
    Mul(Box<Expr>, Box<Expr>),
    Div(Box<Expr>, u64),
    Mod(Box<Expr>, u64),
    Eq(Box<Expr>, Box<Expr>),
    Lt(Box<Expr>, Box<Expr>),
    Ite(Box<Expr>, Box<Expr>, Box<Expr>),
}
#[derive(Clone, Debug)]
pub struct Problem {
    pub initial: Vec<u64>,
    pub choices: u64,
    pub next: Vec<Expr>,
    pub bad: Expr,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Verdict {
    SafeThrough(usize),
    Violation(Vec<u64>),
    Unknown(String),
}

impl Expr {
    fn eval(&self, state: &[u64], input: u64) -> u64 {
        use Expr::*;
        let e = |x: &Self| x.eval(state, input);
        match self {
            Const(c) => *c,
            State(i) => state[*i],
            Input => input,
            Add(a, b) => e(a) + e(b),
            Sub(a, b) => e(a) - e(b),
            Mul(a, b) => e(a) * e(b),
            Div(a, b) => e(a) / b,
            Mod(a, b) => e(a) % b,
            Eq(a, b) => u64::from(e(a) == e(b)),
            Lt(a, b) => u64::from(e(a) < e(b)),
            Ite(a, b, c) => {
                if e(a) != 0 {
                    e(b)
                } else {
                    e(c)
                }
            }
        }
    }
    // Reject unsafe intermediate arithmetic even in a branch that may be unreachable.
    fn bounds(&self, state: &[(u64, u64)], choices: u64) -> Result<(u64, u64), String> {
        use Expr::*;
        let r = |x: &Self| x.bounds(state, choices);
        let err = "expression outside portable integer domain";
        let pair = match self {
            Const(c) => (*c, *c),
            State(i) => *state.get(*i).ok_or("invalid state index")?,
            Input => (0, choices.checked_sub(1).ok_or("input in state predicate")?),
            Add(a, b) => {
                let ((l, h), (x, y)) = (r(a)?, r(b)?);
                (l + x, h + y)
            }
            Mul(a, b) => {
                let ((l, h), (x, y)) = (r(a)?, r(b)?);
                let hi = h.checked_mul(y).ok_or(err)?;
                (l * x, hi)
            }
            Sub(a, b) => {
                let ((l, h), (x, y)) = (r(a)?, r(b)?);
                (l.checked_sub(y).ok_or(err)?, h - x)
            }
            Div(a, b) | Mod(a, b) => {
                if *b == 0 || *b > i64::MAX as u64 {
                    return Err("invalid divisor".into());
                }
                let (l, h) = r(a)?;
                if matches!(self, Div(..)) {
                    (l / b, h / b)
                } else {
                    (0, h.min(b - 1))
                }
            }
            Eq(a, b) | Lt(a, b) => {
                r(a)?;
                r(b)?;
                (0, 1)
            }
            Ite(a, b, c) => {
                r(a)?;
                let ((l, h), (x, y)) = (r(b)?, r(c)?);
                (l.min(x), h.max(y))
            }
        };
        if pair.1 > i64::MAX as u64 {
            Err(err.into())
        } else {
            Ok(pair)
        }
    }
}

impl Problem {
    /// Check shape, types and conservative arithmetic bounds before lowering.
    pub fn validate(&self, depth: usize) -> Result<(), String> {
        if self.initial.is_empty()
            || self.next.len() != self.initial.len()
            || self.choices == 0
            || self.choices > i64::MAX as u64
            || self.initial.iter().any(|&v| v > i64::MAX as u64)
            || depth > 256
        {
            return Err("invalid initial state, shape, domain or depth (max 256)".into());
        }
        let mut s: Vec<_> = self.initial.iter().map(|&x| (x, x)).collect();
        self.bad.bounds(&s, 0)?;
        for _ in 0..depth {
            s = self
                .next
                .iter()
                .map(|x| x.bounds(&s, self.choices))
                .collect::<Result<_, _>>()?;
            self.bad.bounds(&s, 0)?;
        }
        Ok(())
    }
    /// Evaluate a validated transition with an in-domain input.
    pub fn step(&self, state: &[u64], input: u64) -> Vec<u64> {
        self.next.iter().map(|x| x.eval(state, input)).collect()
    }
    pub fn is_bad(&self, state: &[u64]) -> bool {
        self.bad.eval(state, 0) != 0
    }
}

pub mod direct;
mod manyan;
pub mod resources;

// Only fresh, scoped race threads install a token. No state leaks to callers.
thread_local! {
 static STOP: std::cell::OnceCell<std::sync::Arc<std::sync::atomic::AtomicBool>> = const { std::cell::OnceCell::new() };
}
fn cancelled() -> bool {
    STOP.with(|slot| {
        slot.get()
            .is_some_and(|flag| flag.load(std::sync::atomic::Ordering::Relaxed))
    })
}
pub mod workloads;
mod z3;

use std::{
    path::PathBuf,
    process::Command,
    time::{Duration, Instant},
};

fn execute(cmd: &mut Command, timeout: Duration) -> Result<(i32, String), String> {
    use std::io::{Read, Seek};
    use wait_timeout::ChildExt;
    let io = |e: std::io::Error| e.to_string();
    let mut out = tempfile::tempfile().map_err(io)?;
    cmd.stdout(out.try_clone().map_err(io)?)
        .stderr(out.try_clone().map_err(io)?);
    if cancelled() || timeout.is_zero() {
        return Err("cancelled or expired".into());
    }
    let mut child = cmd.spawn().map_err(io)?;
    let waited = if STOP.with(|slot| slot.get().is_some()) {
        let start = Instant::now();
        loop {
            if cancelled() || start.elapsed() >= timeout {
                break Ok(None);
            }
            match child.try_wait() {
                Ok(None) => std::thread::sleep(Duration::from_micros(200)),
                other => break other,
            }
        }
    } else {
        child.wait_timeout(timeout)
    };
    let status = match waited {
        Ok(Some(s)) => s,
        other => {
            let _ = child.kill();
            let _ = child.wait();
            return Err(other.err().map_or_else(|| "solver timeout".into(), io));
        }
    };
    if out.metadata().map_err(io)?.len() > 16 * 1024 * 1024 {
        return Err("solver output too large".into());
    }
    out.rewind().map_err(io)?;
    let mut s = String::new();
    out.read_to_string(&mut s).map_err(io)?;
    Ok((status.code().ok_or("solver terminated by signal")?, s))
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Backend {
    Auto,
    Bfs,
    Manyan,
    Z3,
}

#[derive(Debug, Clone)]
pub struct Options {
    pub backend: Backend,
    pub manyan: Option<PathBuf>,
    pub z3: Option<PathBuf>,
    pub timeout: Duration,
}
impl Default for Options {
    fn default() -> Self {
        Self {
            backend: Backend::Auto,
            manyan: std::env::var_os("MANYAN").map(Into::into),
            z3: std::env::var_os("Z3").map(Into::into),
            timeout: Duration::from_secs(10),
        }
    }
}
#[derive(Debug)]
pub struct Outcome {
    pub attempts: Vec<(Backend, String)>,
    pub verdict: Verdict,
}
impl Problem {
    pub fn replay(&self, actions: &[u64], depth: usize) -> Verdict {
        if let Err(e) = self.validate(depth) {
            return Verdict::Unknown(e);
        }
        if actions.len() > depth || actions.iter().any(|&i| i >= self.choices) {
            return Verdict::Unknown("invalid solver input sequence".into());
        }
        let mut s = self.initial.clone();
        if self.is_bad(&s) {
            return Verdict::Violation(vec![]);
        }
        for (i, &x) in actions.iter().enumerate() {
            s = self.step(&s, x);
            if self.is_bad(&s) {
                return Verdict::Violation(actions[..=i].to_vec());
            }
        }
        Verdict::Unknown("witness did not reproduce".into())
    }
}

mod explicit;
impl Problem {
    /// Heuristics for bounded safety only. Never use a verdict or mutation flag.
    fn order(&self, depth: usize) -> ([Backend; 3], &'static str) {
        use Backend::*;
        if (depth <= 1 && self.choices <= 4096) || self.choices < 8 {
            ([Bfs, Manyan, Z3], "one step or small alphabet")
        } else if self.choices >= 512
            || (self.choices >= 256 && self.initial.len() >= 5)
            || (self.initial.len() >= 8 && depth >= 4 && self.choices >= 12)
        {
            ([Manyan, Z3, Bfs], "wide input or growing history")
        } else {
            (
                [Bfs, Z3, Manyan],
                "moderate branching and possible state merging",
            )
        }
    }
    pub fn check(&self, depth: usize, options: &Options) -> Outcome {
        use Backend::*;
        use Verdict::*;
        let start = Instant::now();
        let mut attempts = vec![];
        if let Err(e) = self.validate(depth) {
            return Outcome {
                attempts,
                verdict: Unknown(e),
            };
        }
        if self.is_bad(&self.initial) || depth == 0 {
            return Outcome {
                attempts: vec![(Bfs, "initial state".into())],
                verdict: if self.is_bad(&self.initial) {
                    Violation(vec![])
                } else {
                    SafeThrough(0)
                },
            };
        }
        let (order, why) = self.order(depth);
        let auto = options.backend == Auto;
        // Try a small set of short prefixes before paying process startup.
        // Missing the bug here never counts as evidence of safety.
        if auto && order[0] != Bfs && !options.timeout.is_zero() {
            for a in 0..self.choices.min(8) {
                let mut s = self.initial.clone();
                for k in 1..=depth.min(4) {
                    s = self.step(&s, a);
                    if self.is_bad(&s) {
                        attempts.push((Bfs, "constant input probe".into()));
                        return Outcome {
                            attempts,
                            verdict: self.replay(&vec![a; k], depth),
                        };
                    }
                }
            }
        }
        let engines = if auto {
            &order[..]
        } else {
            std::slice::from_ref(&options.backend)
        };
        for &engine in engines {
            if cancelled() {
                break;
            }
            let mut remaining = options.timeout.saturating_sub(start.elapsed());
            // Reserve time for one other installed solver or BFS.
            if auto
                && engine == order[0]
                && (engine != Bfs || options.z3.is_some() || options.manyan.is_some())
            {
                remaining -= remaining / 4;
            }
            if remaining.is_zero() {
                break;
            }
            let mut reason: String = if !attempts.is_empty() {
                "fallback after unknown".into()
            } else if auto {
                why.to_string()
            } else {
                "explicit request".into()
            };
            let verdict = match engine {
                Manyan => options
                    .manyan
                    .as_ref()
                    .map(|bin| manyan::solve(self, depth, bin, remaining)),
                Z3 => options
                    .z3
                    .as_ref()
                    .map(|bin| z3::solve(self, depth, bin, remaining)),
                Bfs => Some(explicit::solve(self, depth, remaining)),
                Auto => unreachable!(),
            }
            .unwrap_or_else(|| Unknown("binary not configured".into()));
            if let Unknown(e) = &verdict {
                reason.push_str(&format!(" ({e})"))
            }
            attempts.push((engine, reason));
            match verdict {
                Unknown(_) if auto => continue,
                Violation(a) => {
                    return Outcome {
                        attempts,
                        verdict: self.replay(&a, depth),
                    };
                }
                v => {
                    return Outcome {
                        attempts,
                        verdict: v,
                    };
                }
            }
        }
        Outcome {
            attempts,
            verdict: Unknown("budget exhausted or no backend completed".into()),
        }
    }
}

pub mod graph;
mod graph_solvers;
pub mod induction;
