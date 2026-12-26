//! Z3 via the SMT-LIB 2 command line. The shared range analysis rules out
//! wraparound (and division by zero) before we lower to unsigned bit-vectors.
use crate::{Expr, Problem, Verdict, execute};
use std::fmt::Write as _;
use std::io::Write as _;
use std::path::Path;
use std::process::Command;
use std::time::{Duration, Instant};

fn lower(e: &Expr, t: usize) -> String {
    use Expr::*;
    let at = |x: &Expr| lower(x, t);
    match e {
        Const(n) => format!("(_ bv{n} 64)"),
        State(j) => format!("s{t}_{j}"),
        Input => format!("i{t}"),
        Add(x, y) => format!("(bvadd {} {})", at(x), at(y)),
        Sub(x, y) => format!("(bvsub {} {})", at(x), at(y)),
        Mul(x, y) => format!("(bvmul {} {})", at(x), at(y)),
        Div(x, n) => format!("(bvudiv {} (_ bv{n} 64))", at(x)),
        Mod(x, n) => format!("(bvurem {} (_ bv{n} 64))", at(x)),
        Eq(x, y) => format!("(ite (= {} {}) (_ bv1 64) (_ bv0 64))", at(x), at(y)),
        Lt(x, y) => format!("(ite (bvult {} {}) (_ bv1 64) (_ bv0 64))", at(x), at(y)),
        Ite(c, y, n) => format!("(ite (= {} (_ bv0 64)) {} {})", at(c), at(n), at(y)),
    }
}

fn encode(p: &Problem, depth: usize) -> String {
    let mut q = String::from("(set-logic QF_BV)\n(set-option :produce-models true)\n");
    for (j, value) in p.initial.iter().enumerate() {
        writeln!(q, "(define-fun s0_{j} () (_ BitVec 64) (_ bv{value} 64))").unwrap();
    }
    for t in 0..depth {
        writeln!(q, "(declare-const i{t} (_ BitVec 64))").unwrap();
        writeln!(q, "(assert (bvult i{t} (_ bv{} 64)))", p.choices).unwrap();
        for (j, e) in p.next.iter().enumerate() {
            let next = t + 1;
            writeln!(q, "(declare-const s{next}_{j} (_ BitVec 64))").unwrap();
            writeln!(q, "(assert (= s{next}_{j} {}))", lower(e, t)).unwrap();
        }
    }
    // A total transition relation lets us extend any short violating path.
    // Include the initial state even for a zero-step query.
    q.push_str("(assert (or");
    for t in 0..=depth {
        write!(q, " (distinct {} (_ bv0 64))", lower(&p.bad, t)).unwrap();
    }
    q.push_str("))\n(check-sat)\n");
    q
}

fn witness(text: &str, depth: usize, choices: u64) -> Option<Vec<u64>> {
    // get-value returns pairs in request order. Reject truncated, unexpected
    // or out-of-domain values before handing the actions to native replay.
    let mut rest = text
        .trim()
        .strip_prefix("sat")?
        .trim_start()
        .strip_prefix('(')?;
    let mut actions = Vec::new();
    for t in 0..depth {
        let pair = rest.trim_start().strip_prefix('(')?;
        let (pair, next) = pair.split_once(')')?;
        let mut fields = pair.split_whitespace();
        if fields.next()? != format!("i{t}") {
            return None;
        }
        let hex = fields.next()?.strip_prefix("#x")?;
        let value = u64::from_str_radix(hex, 16).ok()?;
        if hex.len() != 16 || value >= choices || fields.next().is_some() {
            return None;
        }
        actions.push(value);
        rest = next;
    }
    (rest.trim() == ")").then_some(actions)
}

pub(crate) fn run_query(
    query: &str,
    choices: u64,
    depth: usize,
    binary: &Path,
    timeout: Duration,
) -> Result<Verdict, String> {
    let start = Instant::now();
    let mut file = tempfile::NamedTempFile::new().map_err(|e| e.to_string())?;
    file.write_all(query.as_bytes())
        .map_err(|e| e.to_string())?;
    let ask = |file: &tempfile::NamedTempFile| {
        let remaining = timeout.checked_sub(start.elapsed()).ok_or("Z3 timeout")?;
        let (code, text) = execute(
            Command::new(binary).arg("-smt2").arg(file.path()),
            remaining,
        )?;
        if code != 0 {
            return Err(format!("Z3 exited {code}: {text}"));
        }
        Ok(text)
    };
    match ask(&file)?.trim() {
        "unsat" => return Ok(Verdict::SafeThrough(depth)),
        "sat" if depth == 0 => return Ok(Verdict::Violation(vec![])),
        "sat" => {}
        other => return Err(format!("Z3 returned {other}")),
    }
    // An unconditional get-value after UNSAT would be a solver error. Only
    // rerun SAT instances with a model request, under the same time budget.
    let inputs: Vec<_> = (0..depth).map(|t| format!("i{t}")).collect();
    writeln!(file, "(get-value ({}))", inputs.join(" ")).map_err(|e| e.to_string())?;
    witness(&ask(&file)?, depth, choices)
        .map(Verdict::Violation)
        .ok_or_else(|| "invalid Z3 model".to_string())
}

pub(crate) fn solve(p: &Problem, depth: usize, binary: &Path, timeout: Duration) -> Verdict {
    run_query(&encode(p, depth), p.choices, depth, binary, timeout).unwrap_or_else(Verdict::Unknown)
}

#[cfg(test)]
mod tests {
    use super::*;
    use Expr::*;

    #[test]
    fn validates_model_shape_and_input_domain() {
        let text = "sat\n((i0 #x0000000000000001)\n (i1 #x0000000000000002))";
        assert_eq!(witness(text, 2, 3), Some(vec![1, 2]));
        assert_eq!(witness(text, 2, 2), None);
        assert_eq!(witness(text, 3, 3), None);
        assert_eq!(witness(text, 1, 3), None);
        assert_eq!(witness(&text.replace("i1", "i0"), 2, 3), None);
        assert_eq!(witness("unknown", 0, 3), None);
    }

    #[test]
    fn solver_checks_every_prefix() {
        let Some(path) = std::env::var_os("Z3") else {
            return;
        };
        let check = |p: &Problem, depth| solve(p, depth, Path::new(&path), Duration::from_secs(5));
        let mut p = Problem {
            initial: vec![0],
            choices: 3,
            next: vec![Add(State(0).into(), Input.into())],
            bad: Eq(State(0).into(), Const(4).into()),
        };
        assert_eq!(check(&p, 1), Verdict::SafeThrough(1));
        assert_eq!(check(&p, 2), Verdict::Violation(vec![2, 2]));
        p.initial[0] = 4;
        assert_eq!(check(&p, 0), Verdict::Violation(vec![]));
        p.next = vec![Const(0)];
        assert!(matches!(check(&p, 3), Verdict::Violation(_)));
    }
}
