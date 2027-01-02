//! Resource-aware induction and bounded checking for the symbolic IR.
use crate::{Backend, Expr, Options, Outcome, Problem, Verdict, execute};
use serde_json::Value;
use std::{
    path::Path,
    process::Command,
    time::{Duration, Instant},
};

#[derive(Debug)]
pub enum Answer {
    Proved,
    Bounded(Outcome),
}

fn emit(e: &Expr) -> String {
    use Expr::*;
    let bin = |a: &Expr, op: &str, b: &Expr| format!("({} {op} {})", emit(a), emit(b));
    let bit = |s: String| format!("(if {s} {{ 1 }} else {{ 0 }})");
    match e {
        Const(c) => c.to_string(),
        State(i) => format!("self.v{i}"),
        Input => "x".into(),
        Add(a, b) => bin(a, "+", b),
        Sub(a, b) => bin(a, "-", b),
        Mul(a, b) => bin(a, "*", b),
        Div(a, n) => format!("({} / {n})", emit(a)),
        Mod(a, n) => format!("({} % {n})", emit(a)),
        Lt(a, b) => bit(bin(a, "<", b)),
        Eq(a, b) => bit(bin(a, "==", b)),
        Ite(c, t, f) => format!(
            "(if {} != 0 {{ {} }} else {{ {} }})",
            emit(c),
            emit(t),
            emit(f)
        ),
    }
}

// Candidate lower bound for max(expression, constant) and nested choices.
// Spock must prove the candidate for both initialization and preservation.
fn floor(e: &Expr, b: &[(u64, u64)]) -> u64 {
    use Expr::*;
    match e {
        State(i) => b[*i].0,
        Const(x) => *x,
        Ite(test, yes, no) => {
            if let (Lt(left, right), Const(k)) = (&**test, &**yes) {
                if matches!(&**right,Const(n) if n==k) && left == no {
                    return *k;
                }
            }
            floor(yes, b).min(floor(no, b))
        }
        _ => 0,
    }
}

// Close an interval box under all inputs before claiming arithmetic safety
// beyond the requested depth. The box itself is part of the proof goal.
fn spec(p: &Problem) -> Result<String, String> {
    p.validate(1)?;
    let mut bounds: Vec<_> = p.initial.iter().map(|&v| (v, v)).collect();
    for _ in 0..16 {
        let mut next = bounds.clone();
        for (i, e) in p.next.iter().enumerate() {
            let (l, h) = e.bounds(&bounds, p.choices)?;
            next[i] = (
                bounds[i].0.min(l.max(floor(e, &bounds))),
                bounds[i].1.max(h),
            );
        }
        if next != bounds {
            bounds = next;
            continue;
        }
        p.bad.bounds(&bounds, 0)?;
        let join =
            |f: &dyn Fn(usize) -> String| (0..bounds.len()).map(f).collect::<Vec<_>>().join(", ");
        let fields = join(&|i| format!("v{i}: Int"));
        let init = join(&|i| format!("v{i}: {}", p.initial[i]));
        let step = join(&|i| format!("v{i}: {}", emit(&p.next[i])));
        let inv = bounds
            .iter()
            .enumerate()
            .map(|(i, (l, h))| format!("self.v{i} >= {l} && self.v{i} <= {h}"))
            .collect::<Vec<_>>()
            .join(" && ");
        return Ok(format!("struct State {{ {fields} }}
impl State {{
 action init() -> State {{ State {{ {init} }} }}
 action next(self) -> State {{ any x in 0..{} {{ State {{ {step} }} }} }}
 fn safe(self) -> Bool {{ {inv} && {} == 0 }}
}}
model srtl {{ init = State::init; next = State::next; invariants = [State::safe]; deadlock = false; }}",p.choices,emit(&p.bad)));
    }
    Err("no closed arithmetic box".into())
}

fn accepted(code: i32, v: &Value) -> bool {
    code == 0
        && v["version"] == 1
        && v["model"] == "srtl"
        && v["passed"] == true
        && v["outcome"]["kind"] == "proved"
        && v["unchecked"] == serde_json::json!([])
        && v["failed"] == 0
        && v["unknown"] == 0
        && v["proved"] == v["obligations"]
        && v["proved"].as_u64().is_some_and(|n| n > 0)
}

fn prove(p: &Problem, bin: &Path, budget: Duration) -> Result<(), String> {
    let start = Instant::now();
    let source = spec(p)?;
    let dir = tempfile::tempdir().map_err(|e| e.to_string())?;
    let file = dir.path().join("model.spock");
    std::fs::write(&file, source).map_err(|e| e.to_string())?;
    let (code, out) = execute(
        Command::new(bin)
            .args([
                "prove",
                "--json",
                "--no-cache",
                "--workers",
                "1",
                "--triage-depth",
                "0",
            ])
            .arg(file),
        budget.saturating_sub(start.elapsed()),
    )?;
    let v: Value = serde_json::from_str(&out).map_err(|_| {
        format!(
            "invalid report: {}",
            out.chars().take(180).collect::<String>()
        )
    })?;
    if std::env::var_os("DEBUG_PROOF").is_some() {
        eprintln!("{v}");
    }
    if accepted(code, &v) {
        Ok(())
    } else {
        Err(format!("no proof: {}", v["outcome"]))
    }
}

impl Problem {
    /// Auto-select the proof policy while retaining bounded fallback.
    pub fn dispatch(&self, depth: usize, opt: &Options) -> (Answer, String) {
        let bin = std::env::var_os("SPOCK");
        if opt.backend != Backend::Auto
            || bin.is_none()
            || self.choices < 512
            || depth < 2
            || opt.timeout < Duration::from_millis(100)
        {
            return (
                Answer::Bounded(self.check(depth, opt)),
                "bounded: explicit, ineligible or SPOCK unset".into(),
            );
        }
        let start = Instant::now();
        let resources = crate::resources::Resources::detect();
        let mut rest = opt.clone();
        rest.timeout = opt.timeout.saturating_sub(start.elapsed());
        let (answer, why) =
            self.with_resources(depth, &rest, bin.as_deref().map(Path::new), resources);
        (
            answer,
            format!(
                "{} CPUs, {} MiB: {why}",
                resources.cpus, resources.available_mib
            ),
        )
    }
    pub fn with_resources(
        &self,
        depth: usize,
        opt: &Options,
        bin: Option<&Path>,
        resources: crate::resources::Resources,
    ) -> (Answer, String) {
        if resources.cpus == 0 || resources.available_mib < 48 {
            return (
                Answer::Bounded(self.check(depth, opt)),
                "bounded: insufficient proof headroom".into(),
            );
        }
        let race = resources.cpus >= 2
            && resources.available_mib >= 96
            && (opt.manyan.is_some() || opt.z3.is_some());
        self.policy(depth, opt, bin, race)
    }
    /// None or an explicit backend preserves the existing policy.
    pub fn adaptive(&self, depth: usize, opt: &Options, bin: Option<&Path>) -> (Answer, String) {
        self.policy(depth, opt, bin, false)
    }
    fn race(
        &self,
        depth: usize,
        opt: &Options,
        bin: &Path,
        start: Instant,
        budget: Duration,
    ) -> (Answer, String) {
        use std::sync::{
            Arc,
            atomic::{AtomicBool, Ordering},
            mpsc,
        };
        let stop = Arc::new(AtomicBool::new(false));
        std::thread::scope(|scope| {
            let (tx, rx) = mpsc::channel();
            for proof in [true, false] {
                let tx = tx.clone();
                let token = stop.clone();
                let launch = std::thread::Builder::new().spawn_scoped(scope, move || {
                    crate::STOP.with(|slot| slot.set(token).unwrap());
                    let mut rest = opt.clone();
                    rest.timeout = opt.timeout.saturating_sub(start.elapsed());
                    let result = if proof {
                        prove(self, bin, budget.min(rest.timeout)).map(|_| Answer::Proved)
                    } else {
                        Ok(Answer::Bounded(self.check(depth, &rest)))
                    };
                    let _ = tx.send(result);
                });
                if launch.is_err() {
                    break;
                }
            }
            drop(tx);
            let mut reason = String::from("race");
            let mut unknown = None;
            for result in rx {
                match result {
                    Ok(Answer::Bounded(o)) if matches!(o.verdict, Verdict::Unknown(_)) => {
                        unknown = Some(o)
                    }
                    Ok(a) => {
                        stop.store(true, Ordering::Relaxed);
                        return (a, reason);
                    }
                    Err(e) => reason = format!("race: {e}"),
                }
            }
            let mut rest = opt.clone();
            rest.timeout = opt.timeout.saturating_sub(start.elapsed());
            (
                Answer::Bounded(unknown.unwrap_or_else(|| self.check(depth, &rest))),
                reason,
            )
        })
    }
    fn policy(
        &self,
        depth: usize,
        opt: &Options,
        bin: Option<&Path>,
        race: bool,
    ) -> (Answer, String) {
        let start = Instant::now();
        let mut reason = "skip".to_string();
        if let Some(bin) = bin.filter(|_| {
            opt.backend == Backend::Auto
                && depth >= 2
                && self.choices >= 512
                && opt.timeout >= Duration::from_millis(100)
                && self.validate(depth).is_ok()
                && !self.is_bad(&self.initial)
        }) {
            for a in 0..8 {
                let seq = vec![a; depth.min(4)];
                if let v @ Verdict::Violation(_) = self.replay(&seq, depth) {
                    return (
                        Answer::Bounded(Outcome {
                            attempts: vec![(Backend::Bfs, "constant probe".into())],
                            verdict: v,
                        }),
                        "probe".into(),
                    );
                }
            }
            let budget = (opt.timeout / 4)
                .min(Duration::from_millis(250))
                .min(opt.timeout.saturating_sub(start.elapsed()));
            if race {
                return self.race(depth, opt, bin, start, budget);
            }
            match prove(self, bin, budget) {
                Ok(()) => return (Answer::Proved, "sequential induction".into()),
                Err(e) => reason = format!("sequential fallback: {e}"),
            }
        }
        let mut rest = opt.clone();
        rest.timeout = opt.timeout.saturating_sub(start.elapsed());
        (Answer::Bounded(self.check(depth, &rest)), reason)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn reject_partial() {
        let mut v = serde_json::json!({"version":1,"model":"srtl","passed":true,"outcome":{"kind":"proved"},"unchecked":[],"failed":0,"unknown":0,"obligations":5,"proved":5});
        assert!(accepted(0, &v));
        assert!(!accepted(1, &v));
        v["unchecked"] = serde_json::json!(["deadlock"]);
        assert!(!accepted(0, &v));
    }
    #[test]
    fn growing_counter() {
        let p = Problem {
            initial: vec![0],
            choices: 512,
            next: vec![Expr::Add(Expr::State(0).into(), Expr::Const(1).into())],
            bad: Expr::Const(0),
        };
        assert!(spec(&p).is_err());
    }
}
