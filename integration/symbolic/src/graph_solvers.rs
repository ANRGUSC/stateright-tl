//! Bounded reachability on an already exported graph. Input numbers encode
//! states shifted by one. Zero is a synthetic root whose only successors
//! are the initial states. One extra solver step chooses the initial state.
use crate::{Backend, Verdict, graph::Graph, manyan, z3};
use std::{fmt::Write, path::Path, time::Duration};

fn targets(g: &Graph) -> Vec<usize> {
    let mut ids: Vec<_> = g
        .bad
        .iter()
        .enumerate()
        .filter_map(|(i, b)| b.then_some(i))
        .collect();
    // An absent target still goes through the transition solver.
    if ids.is_empty() {
        ids.push(g.edges.len());
    }
    ids
}

fn smt(g: &Graph) -> String {
    let mut s = String::from("(set-logic QF_BV)\n(set-option :produce-models true)\n");
    s.push_str("(define-fun step ((x (_ BitVec 64)) (y (_ BitVec 64))) Bool (or (= x y)\n");
    for (i, row) in g.edges.iter().enumerate() {
        if row.is_empty() {
            continue;
        }
        write!(s, "(and (= x (_ bv{} 64)) (or", i + 1).unwrap();
        for j in row {
            write!(s, " (= y (_ bv{} 64))", j + 1).unwrap();
        }
        s.push_str("))\n");
    }
    s.push_str("))\n");
    for i in 0..=g.depth {
        writeln!(s, "(declare-const i{i} (_ BitVec 64))").unwrap();
    }
    s.push_str("(assert (or");
    for j in &g.initial {
        write!(s, " (= i0 (_ bv{} 64))", j + 1).unwrap();
    }
    s.push_str("))\n");
    for i in 0..g.depth {
        writeln!(s, "(assert (step i{i} i{}))", i + 1).unwrap();
    }
    // Any shorter path can stutter in its final state to reach the bound.
    s.push_str("(assert (or");
    for j in targets(g) {
        write!(s, " (= i{} (_ bv{} 64))", g.depth, j + 1).unwrap();
    }
    s.push_str("))\n(check-sat)\n");
    s
}

// Bound the syntax depth even for large transition tables.
fn or(terms: &[String]) -> String {
    if let [one] = terms {
        return one.clone();
    }
    let (l, r) = terms.split_at(terms.len() / 2);
    format!(r"({} \/ {})", or(l), or(r))
}
fn member(var: &str, ids: &[usize]) -> String {
    or(&ids
        .iter()
        .map(|id| format!("({var} = {})", id + 1))
        .collect::<Vec<_>>())
}
fn tla(g: &Graph) -> String {
    let mut terms = vec![
        format!(r"((input = 0) /\ {})", member("i", &g.initial)),
        r"((input # 0) /\ (input = i))".to_string(),
    ];
    for (i, row) in g.edges.iter().enumerate() {
        if !row.is_empty() {
            terms.push(format!(r"((input = {}) /\ {})", i + 1, member("i", row)));
        }
    }
    format!(
        r"---- MODULE Model ----
EXTENDS Integers
VARIABLE
  \* @type: Int;
  input
Init == input = 0
Next == \E i \in Int :
    /\ input' = i
    /\ {}
Safe == ~{}
====
",
        or(&terms),
        member("input", &targets(g))
    )
}

pub(crate) fn solve(g: &Graph, backend: Backend, binary: &Path, timeout: Duration) -> Verdict {
    let choices = g.edges.len() as u64 + 1;
    let k = g.depth + 1;
    let answer = match backend {
        Backend::Manyan => manyan::run_query(&tla(g), choices, k, binary, timeout),
        Backend::Z3 => z3::run_query(&smt(g), choices, k, binary, timeout),
        _ => return Verdict::Unknown("expected a symbolic solver".into()),
    };
    match answer {
        Ok(Verdict::SafeThrough(n)) if n == k => Verdict::SafeThrough(g.depth),
        Ok(Verdict::Violation(mut path)) if !path.is_empty() && !path.contains(&0) => {
            path.dedup();
            for id in &mut path {
                *id -= 1;
            }
            Verdict::Violation(path)
        }
        Err(e) => Verdict::Unknown(e),
        _ => Verdict::Unknown("invalid graph solver response".into()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn bounded_paths_and_dead_ends() {
        for (backend, var) in [(Backend::Z3, "Z3"), (Backend::Manyan, "MANYAN")] {
            let Some(path) = std::env::var_os(var) else {
                continue;
            };
            let check = |g: &Graph| solve(g, backend, Path::new(&path), Duration::from_secs(10));
            let mut g = Graph {
                initial: vec![0, 1],
                edges: vec![vec![], vec![2], vec![3], vec![]],
                bad: vec![false; 4],
                depth: 3,
            };
            assert_eq!(check(&g), Verdict::SafeThrough(3));
            g.bad[3] = true;
            assert_eq!(check(&g), Verdict::Violation(vec![1, 2, 3]));
            g.depth = 1;
            assert_eq!(check(&g), Verdict::SafeThrough(1));
            g.depth = 0;
            g.bad[0] = true;
            assert_eq!(check(&g), Verdict::Violation(vec![0]));
        }
    }
}
