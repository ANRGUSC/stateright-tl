//! Tests of the kernel through its own interface. They live outside `kernel.rs`
//! because that file is translated to Lean as it stands.
use super::kernel::*;

struct Always;
impl Poll for Always {
    fn poll(&mut self) -> bool {
        true
    }
}
struct Never;
impl Poll for Never {
    fn poll(&mut self) -> bool {
        false
    }
}
const FREE: Limits = Limits {
    nodes: usize::MAX,
    edges: usize::MAX,
};

fn graph(n: usize, roots: &[usize], edges: &[(usize, usize)]) -> Graph {
    let mut row = vec![0];
    let mut dst = vec![];
    for s in 0..n {
        dst.extend(edges.iter().filter(|e| e.0 == s).map(|e| e.1));
        row.push(dst.len());
    }
    Graph {
        roots: roots.to_vec(),
        row,
        dst,
    }
}

/// Every graph on three nodes with every set of active nodes.
#[test]
fn components_of_all_small_graphs() {
    let mut cases = 0;
    for bits in 0..512u32 {
        let edges: Vec<_> = (0..9)
            .filter(|i| bits & (1 << i) != 0)
            .map(|i| (i / 3, i % 3))
            .collect();
        let g = graph(3, &[0], &edges);
        for mask in 0..8u32 {
            let active: Vec<_> = (0..3).map(|i| mask & (1 << i) != 0).collect();
            let label = components(&g.row, &g.dst, &active, &mut Always).unwrap();
            let mut reach = [[false; 3]; 3];
            for (i, row) in reach.iter_mut().enumerate() {
                row[i] = true;
            }
            for _ in 0..3 {
                for &(a, b) in &edges {
                    if active[a] && active[b] {
                        for row in reach.iter_mut() {
                            row[b] |= row[a];
                        }
                    }
                }
            }
            for a in (0..3).filter(|&a| active[a]) {
                assert!(active[label[a]] && reach[a][label[a]] && reach[label[a]][a]);
                for b in (0..3).filter(|&b| active[b]) {
                    assert_eq!(label[a] == label[b], reach[a][b] && reach[b][a]);
                }
            }
            cases += 1;
        }
    }
    assert_eq!(cases, 4096);
}

/// Neither shape may use the call stack.
#[test]
fn components_of_long_cycles_and_chains() {
    let n = 100_000;
    let chain: Vec<_> = (0..n - 1).map(|i| (i, i + 1)).collect();
    let row = |extra: usize| (0..=n).map(|i| i.min(n - 1) + extra * (i / n)).collect();
    let mut dst: Vec<_> = chain.iter().map(|e| e.1).collect();
    let active = vec![true; n];
    let label = components(&row(0), &dst, &active, &mut Always).unwrap();
    assert!(label.iter().enumerate().all(|(i, &l)| i == l));
    dst.push(0);
    let label = components(&row(1), &dst, &active, &mut Always).unwrap();
    assert!(label.iter().all(|&l| l == label[0]));
}

#[test]
fn malformed_input_is_rejected() {
    let atom = || Formula {
        nodes: vec![Node::Atom(0)],
        root: 0,
        atoms: vec![vec![true]],
    };
    let run = |g: &Graph, fair: Vec<Class>, f: &Formula| {
        matches!(check(g, &fair, f, &FREE, &mut Always), Outcome::Invalid)
    };
    let good = || graph(1, &[0], &[(0, 0)]);
    assert!(!run(&good(), vec![], &atom()));
    let mut bad = vec![good(), good(), good(), good(), good(), good()];
    bad[0].roots.clear();
    bad[1].roots[0] = 1;
    bad[2].dst[0] = 1;
    bad[3].row.clear();
    bad[4].row = vec![0, 2];
    bad[5].row = vec![1, 1];
    for g in &bad {
        assert!(run(g, vec![], &atom()));
    }
    for nodes in [
        vec![],
        vec![Node::Atom(1)],
        vec![Node::Not(0)],
        vec![Node::Const(true), Node::Until(0, 1)],
    ] {
        let f = Formula { nodes, ..atom() };
        assert!(run(&good(), vec![], &f));
    }
    let f = Formula { root: 1, ..atom() };
    assert!(run(&good(), vec![], &f));
    let f = Formula {
        atoms: vec![vec![]],
        ..atom()
    };
    assert!(run(&good(), vec![], &f));
    let class = |enabled, taken| Class {
        strong: false,
        enabled,
        taken,
    };
    assert!(run(&good(), vec![class(vec![], vec![true])], &atom()));
    assert!(run(&good(), vec![class(vec![true], vec![])], &atom()));
}

#[test]
fn interruption_and_limits_are_inconclusive() {
    let g = graph(2, &[0], &[(0, 1), (1, 0)]);
    let f = Formula {
        nodes: vec![Node::Const(true)],
        root: 0,
        atoms: vec![],
    };
    let run = |lim: &Limits| check(&g, &vec![], &f, lim, &mut Always);
    assert!(matches!(run(&FREE), Outcome::Verified));
    assert!(matches!(
        check(&g, &vec![], &f, &FREE, &mut Never),
        Outcome::Stopped
    ));
    let none = Limits { nodes: 0, ..FREE };
    assert!(matches!(run(&none), Outcome::Stopped));
}

/// Replay is what a violation rests on, so each defect in a trace must fail it.
#[test]
fn replay_rejects_mutated_traces() {
    // 0 -> 1 -> 2 -> 1 with a second edge 2 -> 0. The goal is state 3, never reached.
    let g = graph(4, &[0], &[(0, 1), (1, 2), (2, 1), (2, 0), (3, 3)]);
    let f = |atom: Vec<bool>| Formula {
        nodes: vec![Node::Const(true), Node::Atom(0), Node::Until(0, 1)],
        root: 2,
        atoms: vec![atom],
    };
    let never = f(vec![false, false, false, false, true]);
    let trace = |start, prefix: &[_], cycle: &[_]| Trace {
        start,
        prefix: prefix.to_vec(),
        cycle: cycle.to_vec(),
    };
    let class = |strong, enabled: Vec<bool>, taken: Vec<bool>| Class {
        strong,
        enabled,
        taken,
    };
    let ok = |t: &Trace| refutes(&g, &vec![], &never, t);
    assert!(ok(&trace(0, &[(0, 0)], &[(1, 0), (2, 0)])));
    for bad in [
        trace(1, &[], &[(1, 0), (2, 0)]),               // not initial
        trace(0, &[(0, 0)], &[]),                       // no cycle
        trace(0, &[(0, 0)], &[(1, 0)]),                 // cycle not closed
        trace(0, &[(0, 1)], &[(1, 0), (2, 0)]),         // no such slot
        trace(0, &[(0, 0)], &[(1, 0), (2, 1)]),         // leads elsewhere
        trace(0, &[(0, 0)], &[(2, 0), (1, 0)]),         // steps out of order
        trace(0, &[(0, 0), (1, 0)], &[(1, 0), (2, 0)]), // wrong entry
    ] {
        assert!(!ok(&bad));
    }
    let good = trace(0, &[(0, 0)], &[(1, 0), (2, 0)]);
    // The formula holds on the trace.
    let soon = f(vec![false, true, false, false, true]);
    assert!(!refutes(&g, &vec![], &soon, &good));
    // The edge from 2 back to 0 is enabled in state 2 only and never taken.
    let back = |strong| {
        let mut taken = vec![false; 5];
        taken[3] = true;
        vec![class(strong, vec![false, false, true, false], taken)]
    };
    assert!(refutes(&g, &back(false), &never, &good));
    assert!(!refutes(&g, &back(true), &never, &good));
}

/// Two states with every edge, and the formula `!G(a -> X^k a)` with `a` true at state 1.
fn window(k: usize) -> (Graph, Formula) {
    let g = graph(2, &[0], &[(0, 0), (0, 1), (1, 0), (1, 1)]);
    let mut nodes = vec![Node::Atom(0)];
    nodes.extend((0..k).map(Node::Next));
    nodes.extend([
        Node::Not(0),
        Node::Or(k + 1, k),
        Node::Const(false),
        Node::Release(k + 3, k + 2),
        Node::Not(k + 4),
    ]);
    let f = Formula {
        root: nodes.len() - 1,
        nodes,
        atoms: vec![vec![false, false, true, true]],
    };
    (g, f)
}

/// The product has a start and one node for each state and set of pending
/// steps. The bucket tables grow several times to hold them. If growing lost
/// entries, nodes would be added twice and exceed the exact limit.
#[test]
fn growing_tables_keep_their_entries() {
    for k in [3, 8, 12] {
        let (g, f) = window(k);
        let run = |nodes| {
            let limits = Limits {
                nodes,
                edges: usize::MAX,
            };
            check(&g, &vec![], &f, &limits, &mut Always)
        };
        let size = 1 + (2 << k);
        assert!(matches!(run(size), Outcome::Violated(_)));
        assert!(matches!(run(size - 1), Outcome::Stopped));
    }
}
