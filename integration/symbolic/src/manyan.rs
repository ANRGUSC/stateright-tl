//! Bounded invariant checking with Manyan. The dispatcher checks the integer
//! ranges before lowering and replays each returned input sequence natively.

use crate::{Expr, Problem, Verdict, execute};
use std::{fmt::Write, fs, path::Path, process::Command, time::Duration};

fn term(e: &Expr) -> String {
    use Expr::*;
    match e {
        Const(n) => n.to_string(),
        State(i) => format!("s{i}"),
        Input => "i".into(),
        Add(a, b) => format!("({} + {})", term(a), term(b)),
        Sub(a, b) => format!("({} - {})", term(a), term(b)),
        Mul(a, b) => format!("({} * {})", term(a), term(b)),
        Div(a, d) => format!("({} \\div {d})", term(a)),
        Mod(a, d) => format!("({} % {d})", term(a)),
        Eq(a, b) => format!("(IF ({} = {}) THEN 1 ELSE 0)", term(a), term(b)),
        Lt(a, b) => format!("(IF ({} < {}) THEN 1 ELSE 0)", term(a), term(b)),
        Ite(c, a, b) => format!("(IF ({} # 0) THEN {} ELSE {})", term(c), term(a), term(b)),
    }
}

fn module(p: &Problem) -> String {
    let mut s = String::from(
        "---- MODULE Model ----\nEXTENDS Integers\nVARIABLE\n  \\* @type: Int;\n  input\n",
    );
    for j in 0..p.initial.len() {
        writeln!(s, "VARIABLE\n  \\* @type: Int;\n  s{j}").unwrap();
    }
    s.push_str("Init == input = 0\n");
    for (j, v) in p.initial.iter().enumerate() {
        writeln!(s, "    /\\ s{j} = {v}").unwrap();
    }
    // A guarded integer avoids enumerating a wide range. Record the action
    // explicitly because different inputs can produce identical native states.
    writeln!(
        s,
        "Next == \\E i \\in Int :\n    /\\ i >= 0 /\\ i < {}\n    /\\ input' = i",
        p.choices
    )
    .unwrap();
    for (j, e) in p.next.iter().enumerate() {
        writeln!(s, "    /\\ s{j}' = {}", term(e)).unwrap();
    }
    writeln!(s, "Safe == ({} = 0)\n====", term(&p.bad)).unwrap();
    s
}

fn inputs(trace: &str, choices: u64, depth: usize) -> Result<Vec<u64>, String> {
    let itf: serde_json::Value = serde_json::from_str(trace).map_err(|e| e.to_string())?;
    let states = itf["states"].as_array().ok_or("missing ITF states")?;
    if states.is_empty() || states.len() - 1 > depth || itf.get("loop").is_some() {
        return Err("invalid Manyan safety trace length or loop".into());
    }
    let mut actions = Vec::with_capacity(states.len() - 1);
    for (index, state) in states.iter().enumerate() {
        let value = state["input"]["#bigint"]
            .as_str()
            .and_then(|s| s.parse::<u64>().ok())
            .ok_or("missing or invalid ITF input")?;
        if state["#meta"]["index"].as_u64() != Some(index as u64)
            || (index == 0 && value != 0)
            || value >= choices
        {
            return Err("invalid ITF index or input outside domain".into());
        }
        if index > 0 {
            actions.push(value);
        }
    }
    Ok(actions)
}

pub(crate) fn run_query(
    query: &str,
    choices: u64,
    depth: usize,
    binary: &Path,
    timeout: Duration,
) -> Result<Verdict, String> {
    let dir = tempfile::tempdir().map_err(|e| e.to_string())?;
    fs::write(dir.path().join("Model.tla"), query).map_err(|e| e.to_string())?;
    fs::write(
        dir.path().join("Model.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Safe\n",
    )
    .map_err(|e| e.to_string())?;
    let path = if binary.components().count() > 1 {
        std::path::absolute(binary).map_err(|e| e.to_string())?
    } else {
        binary.to_owned()
    };
    let mut cmd = Command::new(path);
    cmd.current_dir(dir.path())
        .args(["-symbolic", "-length"])
        .arg(depth.to_string())
        .args(["-run-dir", "out", "-config", "Model.cfg", "Model.tla"]);
    let (status, output) = execute(&mut cmd, timeout)?;
    let completed = format!(
        "Model checking completed. No error has been found in behaviors of up to {depth} steps."
    );
    if status == 0 && output.trim_end().lines().last() == Some(completed.as_str()) {
        return Ok(Verdict::SafeThrough(depth));
    }
    if status == 12
        && output.lines().any(|line| {
            matches!(
                line,
                "Error: Invariant Safe is violated."
                    | "Error: Invariant Safe is violated by the initial state:"
            )
        })
    {
        let trace = fs::read_to_string(dir.path().join("out/violation.itf.json"))
            .map_err(|e| format!("missing Manyan counterexample: {e}"))?;
        return inputs(&trace, choices, depth).map(Verdict::Violation);
    }
    Err(format!("unexpected Manyan status {status}: {output}"))
}

pub(crate) fn solve(p: &Problem, depth: usize, binary: &Path, timeout: Duration) -> Verdict {
    run_query(&module(p), p.choices, depth, binary, timeout).unwrap_or_else(Verdict::Unknown)
}

#[cfg(test)]
mod tests {
    use super::*;
    use Expr::*;

    #[test]
    fn reject_malformed_or_out_of_bounds_traces() {
        let trace = r##"{"states":[{"#meta":{"index":0},"input":{"#bigint":"0"}},
            {"#meta":{"index":1},"input":{"#bigint":"4"}}]}"##;
        assert_eq!(inputs(trace, 5, 1).unwrap(), vec![4]);
        assert!(inputs(trace, 4, 1).is_err());
        assert!(inputs(trace, 5, 0).is_err());
        assert!(inputs(&trace.replace("index\":1", "index\":3"), 5, 1).is_err());
        assert!(inputs(&trace.replace("#bigint", "other"), 5, 1).is_err());
        assert!(inputs(r#"{"states":[]}"#, 5, 0).is_err());
        assert!(inputs("truncated", 5, 1).is_err());
    }

    #[test]
    fn check_horizon_and_recover_actions() {
        let Some(bin) = std::env::var_os("MANYAN") else {
            return;
        };
        let p = Problem {
            initial: vec![0],
            choices: 4096,
            next: vec![Add(Box::new(State(0)), Box::new(Input))],
            bad: Eq(Box::new(State(0)), Box::new(Const(8190))),
        };
        let check = |p: &Problem, depth| solve(p, depth, Path::new(&bin), Duration::from_secs(10));
        assert_eq!(check(&p, 1), Verdict::SafeThrough(1));
        assert_eq!(check(&p, 2), Verdict::Violation(vec![4095, 4095]));
        assert_eq!(
            check(&Problem { bad: Const(2), ..p }, 0),
            Verdict::Violation(vec![])
        );
    }

    #[test]
    fn arithmetic_and_simultaneous_assignments() {
        let Some(bin) = std::env::var_os("MANYAN") else {
            return;
        };
        let b = Box::new;
        // Only i=2 gives ((4*i + 5 - 1) div 2) % 7 == 6. The second
        // variable must contain the old first variable after this step.
        let numerator = Sub(
            b(Add(b(Mul(b(Input), b(Const(4)))), b(State(0)))),
            b(Const(1)),
        );
        let p = Problem {
            initial: vec![5, 0],
            choices: 6,
            next: vec![
                Ite(
                    b(Lt(b(Input), b(Const(2)))),
                    b(Const(0)),
                    b(Mod(b(Div(b(numerator), 2)), 7)),
                ),
                State(0),
            ],
            bad: Mul(
                b(Eq(b(State(0)), b(Const(6)))),
                b(Eq(b(State(1)), b(Const(5)))),
            ),
        };
        assert_eq!(
            solve(&p, 1, Path::new(&bin), Duration::from_secs(10)),
            Verdict::Violation(vec![2])
        );
    }
}
