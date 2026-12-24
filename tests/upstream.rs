#![cfg(feature = "temporal")]

mod common;
use common::Net;
use rand::{RngExt, SeedableRng, rngs::StdRng};
use stateright::temporal::{Graph, Limits, Mode, Verdict};
use stateright::{BfsChecker, DfsChecker, Fairness, Property, Specification};

fn results(m: &Net, mode: Mode, assuming: &[Fairness<u8>]) -> [Verdict; 3] {
    let spec = Specification {
        properties: &[
            Property::always_reachable("possible", &|s| *s == 1),
            Property::eventually("eventual", &|s| *s == 1),
            Property::leads_to("response", &|s| *s == 2, &|s| *s == 1),
        ],
        assuming,
    };
    let g = Graph::explore(m, mode, Limits::default()).unwrap();
    let results = g.properties(&spec).into_iter().map(|(_, v)| v);
    let results: Vec<_> = results
        .inspect(|v| {
            if let Verdict::Violated(t) = v {
                assert!(g.replay(t))
            }
        })
        .collect();
    results.try_into().unwrap()
}

#[test]
fn reachable_trap_and_late_trigger() {
    let m = Net(vec![1], vec![(1, 2), (2, 2)], None);
    let results = results(&m, Mode::Terminal, &[]);
    assert_eq!(results[1], Verdict::Verified);
    let Verdict::Violated(trap) = &results[0] else {
        panic!("{results:?}")
    };
    assert!(trap.prefix.len() == 1 && trap.cycle.is_empty());
    let Verdict::Violated(late) = &results[2] else {
        panic!("{results:?}")
    };
    assert!(!late.cycle.is_empty());
}

#[test]
fn possible_is_distinct_from_inevitable_and_fair() {
    for (edges, fairness, holds) in [
        (vec![(2, 2), (2, 1)], None, false),
        (vec![(2, 2), (2, 1)], Some(false), true),
        (vec![(2, 0), (0, 2), (2, 1)], Some(false), false),
        (vec![(2, 0), (0, 2), (2, 1)], Some(true), true),
    ] {
        let fairness: &[Fairness<u8>] = match fairness {
            None => &[],
            Some(false) => &[Fairness::weak(&|a| *a == 1)],
            Some(true) => &[Fairness::strong(&|a| *a == 1)],
        };
        let results = results(&Net(vec![2], edges, None), Mode::Terminal, fairness);
        assert_eq!(results[0], Verdict::Verified);
        for v in &results[1..] {
            match v {
                Verdict::Verified if holds => (),
                Verdict::Violated(_) if !holds => (),
                _ => panic!("{results:?}"),
            }
        }
    }
}

#[test]
fn absent_trigger_and_multiple_initials() {
    let results = results(&Net(vec![1, 0], vec![], None), Mode::Tlc, &[]);
    assert!(matches!(results[0], Verdict::Violated(_)));
    assert_eq!(results[2], Verdict::Verified);
}

/// The default checkers search for cycles in their own way. Compare them with
/// the exact graph, whose progress checks use the verified kernel.
#[test]
fn default_checkers_agree_with_the_graph() {
    let mut r = StdRng::seed_from_u64(20_261_224);
    let mut violated = [0; 3];
    for case in 0..5_000 {
        let n = r.random_range(1..6u8);
        let mut edges: Vec<(u8, u8)> = (0..r.random_range(0..12))
            .map(|_| (r.random_range(0..n), r.random_range(0..n)))
            .collect();
        edges.sort();
        edges.dedup();
        let m = Net(vec![0], edges, None);
        let mut set = || r.random_range(0..1u8 << n);
        let (p, q, a, b) = (set(), set(), set(), set());
        let (p, q) = (move |s: &u8| p >> s & 1 == 1, move |s: &u8| q >> s & 1 == 1);
        // The action is the destination.
        let (a, b) = (move |t: &u8| a >> t & 1 == 1, move |t: &u8| b >> t & 1 == 1);
        let classes = [Fairness::weak(&a), Fairness::strong(&b)];
        let spec = Specification {
            properties: &[
                Property::always_reachable("possible", &q),
                Property::eventually("eventual", &q),
                Property::leads_to("response", &p, &q),
            ],
            assuming: &classes[r.random_range(0..3)..],
        };
        let g = Graph::explore(&m, Mode::Terminal, Limits::default()).unwrap();
        let bfs = BfsChecker::default().check(&m, &spec);
        let dfs = DfsChecker::default().check(&m, &spec);
        for (i, (name, v)) in g.properties(&spec).into_iter().enumerate() {
            let expected = match v {
                Verdict::Verified => stateright::Verdict::Satisfied,
                Verdict::Violated(t) => {
                    assert!(g.replay(&t));
                    violated[i] += 1;
                    stateright::Verdict::Violated
                }
                v => panic!("{v:?}"),
            };
            assert_eq!(bfs.verdict(name), expected, "BFS, case {case}, {name}");
            assert_eq!(dfs.verdict(name), expected, "DFS, case {case}, {name}");
        }
    }
    println!("violated {violated:?}");
    assert!(violated.iter().all(|&n| (500..4_500).contains(&n)));
}
