#[derive(Clone, Debug)]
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

mod manyan;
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
    let mut child = cmd.spawn().map_err(io)?;
    let status = match child.wait_timeout(timeout) {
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
