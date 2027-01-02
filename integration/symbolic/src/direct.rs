//! Direct bounded checking of a scalar Rust step. No state graph is built.
use crate::{Verdict, manyan, z3};
use srtl_extract::{Node::*, Program, extract};
use std::{fmt::Write, path::Path, time::Duration};

// For nonnegative values the same interpreter can propagate upper bounds.
fn step(p: &Program, s: &[u64], input: u64, bounds: bool) -> Result<Vec<u64>, String> {
    let mut v: Vec<u64> = Vec::new();
    for node in &p.nodes {
        let n = match *node {
            Const(n) => n,
            State(j) => s[j],
            Input => input,
            Add(a, b) => v[a].checked_add(v[b]).ok_or("addition overflow")?,
            Mul(a, b) => v[a].checked_mul(v[b]).ok_or("multiplication overflow")?,
            Div(_, d) | Mod(_, d) if d == 0 || d > i64::MAX as u64 => {
                return Err("unsupported divisor".into());
            }
            Div(a, d) => v[a] / d,
            Mod(a, d) => {
                if bounds {
                    v[a].min(d - 1)
                } else {
                    v[a] % d
                }
            }
            Eq(a, b) => u64::from(bounds || v[a] == v[b]),
            Lt(a, b) => u64::from(bounds || v[a] < v[b]),
            Ite(c, a, b) => {
                if bounds {
                    v[a].max(v[b])
                } else if v[c] != 0 {
                    v[a]
                } else {
                    v[b]
                }
            }
        };
        if n > i64::MAX as u64 {
            return Err("outside shared integer range".into());
        }
        v.push(n);
    }
    Ok(p.outputs.iter().map(|&j| v[j]).collect())
}

fn smt(p: &Program, k: u64, d: usize) -> String {
    let mut q = String::from("(set-logic QF_BV)\n(set-option :produce-models true)\n");
    let bv = |x: u64| format!("(_ bv{x} 64)");
    let mut s = vec![bv(0); p.outputs.len()];
    let mut bad = Vec::new();
    for t in 0..d {
        writeln!(
            q,
            "(declare-const i{t} (_ BitVec 64))\n(assert (bvult i{t} {}))",
            bv(k)
        )
        .unwrap();
        let n = |a: usize| format!("n{t}_{a}");
        for (j, node) in p.nodes.iter().enumerate() {
            let rhs = match *node {
                Const(x) => bv(x),
                State(x) => s[x].clone(),
                Input => format!("i{t}"),
                Add(a, b) => format!("(bvadd {} {})", n(a), n(b)),
                Mul(a, b) => format!("(bvmul {} {})", n(a), n(b)),
                Div(a, x) => format!("(bvudiv {} {})", n(a), bv(x)),
                Mod(a, x) => format!("(bvurem {} {})", n(a), bv(x)),
                Eq(a, b) => format!("(ite (= {} {}) {} {})", n(a), n(b), bv(1), bv(0)),
                Lt(a, b) => format!("(ite (bvult {} {}) {} {})", n(a), n(b), bv(1), bv(0)),
                Ite(c, a, b) => format!("(ite (= {} {}) {} {})", n(c), bv(0), n(b), n(a)),
            };
            writeln!(q, "(define-fun {} () (_ BitVec 64) {rhs})", n(j)).unwrap();
        }
        s = p.outputs.iter().copied().map(n).collect();
        bad.push(format!("(distinct {} {})", s.last().unwrap(), bv(0)));
    }
    writeln!(q, "(assert (or {}))\n(check-sat)", bad.join(" ")).unwrap();
    q
}

fn tla(p: &Program, k: u64) -> String {
    let mut q = String::from("---- MODULE Model ----\nEXTENDS Integers\n");
    let vars = std::iter::once("input".to_owned())
        .chain((0..p.outputs.len()).map(|j| format!("s{j}")))
        .chain((0..p.nodes.len()).map(|j| format!("n{j}")))
        .collect::<Vec<_>>();
    for x in &vars {
        writeln!(q, "VARIABLE\n  \\* @type: Int;\n  {x}").unwrap();
    }
    q.push_str("Init == TRUE\n");
    for x in &vars {
        writeln!(q, "    /\\ {x} = 0").unwrap();
    }
    writeln!(
        q,
        "Next == \\E i \\in Int :\n    /\\ i >= 0 /\\ i < {k}\n    /\\ input' = i"
    )
    .unwrap();
    for (j, node) in p.nodes.iter().enumerate() {
        let rhs = match *node {
            Const(x) => x.to_string(),
            State(x) => format!("s{x}"),
            Input => "i".to_string(),
            Add(a, b) => format!("n{a}' + n{b}'"),
            Mul(a, b) => format!("n{a}' * n{b}'"),
            Div(a, x) => format!("n{a}' \\div {x}"),
            Mod(a, x) => format!("n{a}' % {x}"),
            Eq(a, b) => format!("IF n{a}' = n{b}' THEN 1 ELSE 0"),
            Lt(a, b) => format!("IF n{a}' < n{b}' THEN 1 ELSE 0"),
            Ite(c, a, b) => format!("IF n{c}' # 0 THEN n{a}' ELSE n{b}'"),
        };
        writeln!(q, "    /\\ n{j}' = ({rhs})").unwrap();
    }
    for (j, n) in p.outputs.iter().enumerate() {
        writeln!(q, "    /\\ s{j}' = n{n}'").unwrap();
    }
    writeln!(q, "Safe == (s{} = 0)\n====", p.outputs.len() - 1).unwrap();
    q
}

/// All-zero initial state, last output nonzero signals failure.
pub fn check(
    src: &str,
    k: u64,
    d: usize,
    backend: &str,
    binary: &Path,
    timeout: Duration,
) -> Result<Verdict, String> {
    if k == 0 || k > i64::MAX as u64 || d == 0 || d > 256 {
        return Err("invalid domain or depth".into());
    }
    let p = extract(src)?;
    if p.outputs.is_empty() {
        return Err("empty state".into());
    }
    let mut s = vec![0; p.outputs.len()];
    for _ in 0..d {
        s = step(&p, &s, k - 1, true)?;
    }
    let verdict = match backend {
        "z3" => z3::run_query(&smt(&p, k, d), k, d, binary, timeout),
        "manyan" => manyan::run_query(&tla(&p, k), k, d, binary, timeout),
        _ => return Err("expected z3 or manyan".into()),
    }?;
    if let Verdict::Violation(inputs) = verdict {
        s.fill(0);
        for (t, &i) in inputs.iter().enumerate() {
            s = step(&p, &s, i, false)?;
            if s.last() != Some(&0) {
                return Ok(Verdict::Violation(inputs[..=t].to_vec()));
            }
        }
        return Err("solver trace did not reproduce".into());
    }
    Ok(verdict)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[allow(clippy::manual_range_contains)]
    mod raft {
        include!("../direct/raft/step.rs");
    }
    #[allow(clippy::collapsible_else_if)]
    mod mal {
        include!("../direct/malachite/step.rs");
    }

    fn compare<const N: usize>(src: &str, k: u64, f: fn([u64; N], u64) -> [u64; N]) {
        let p = extract(src).unwrap();
        let mut seed = 1482u64;
        for _ in 0..100 {
            let mut s = [0; N];
            for _ in 0..64 {
                seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
                let i = (seed >> 32) % k;
                let actual = step(&p, &s, i, false).unwrap();
                s = f(s, i);
                assert_eq!(actual, s);
            }
        }
    }
    #[test]
    fn compiled_steps_match() {
        compare(include_str!("../direct/raft/step.rs"), 16, raft::step);
        compare(include_str!("../direct/malachite/step.rs"), 3, mal::step);
    }
    #[test]
    fn range_overflow_rejected_before_solving() {
        let src = "fn step(s:[u64;1],input:u64)->[u64;1]{[s[0]+9223372036854775807]}";
        assert_eq!(
            check(src, 1, 2, "z3", Path::new("/missing"), Duration::ZERO).unwrap_err(),
            "outside shared integer range"
        );
    }
    #[test]
    fn live_nonsticky_failure() {
        let src =
            "fn step(s:[u64;2],input:u64)->[u64;2]{[s[0]+1,if s[0]==1 && input*2==4 {1}else{0}]}";
        for b in ["z3", "manyan"] {
            let Some(binary) = std::env::var_os(b.to_uppercase()) else {
                continue;
            };
            let v = check(src, 3, 3, b, Path::new(&binary), Duration::from_secs(10)).unwrap();
            assert!(
                matches!(v,Verdict::Violation(ref x) if x.len()==2 && x[1]==2),
                "{v:?}"
            );
        }
    }
}
