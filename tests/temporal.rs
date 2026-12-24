#![cfg(feature = "temporal")]
mod common;
use common::{HIT, Net};
use stateright::temporal::*;
#[test]
fn graph() {
    let m = Net(
        vec![0, 0, 2],
        vec![(0, 255), (0, 2), (0, 2), (2, 2), (2, 3)],
        None,
    );
    let g = Graph::explore(&m, Mode::Terminal, Limits::default()).unwrap();
    assert_eq!(g.initial(), [0, 1]);
    assert_eq!(g.stats().edges, 5);
    assert_eq!(g.edges(0)[0].index, Some(1));
    assert!(g.terminal(2));
    assert_eq!(g.stats().depth, 1);
    for (l, r) in [
        (
            Limits {
                depth: Some(0),
                ..Default::default()
            },
            Reason::Depth,
        ),
        (
            Limits {
                states: Some(1),
                ..Default::default()
            },
            Reason::States,
        ),
        (
            Limits {
                bytes: Some(0),
                ..Default::default()
            },
            Reason::Memory,
        ),
        (
            Limits {
                edges: Some(1),
                ..Default::default()
            },
            Reason::Edges,
        ),
    ] {
        assert_eq!(Graph::explore(&m, Mode::Terminal, l).err(), Some(r));
    }
}

#[test]
fn eventually() {
    for (init, edges, ok) in [
        (vec![0], vec![(0, 0)], false),
        (vec![0], vec![(0, 2), (2, 0), (2, 1), (1, 0)], false),
        (vec![0], vec![(0, 1), (0, 2), (1, 3), (2, 3)], false),
        (
            vec![0],
            vec![(0, 2), (0, 3), (2, 1), (3, 1), (1, 4), (4, 4)],
            true,
        ),
        (vec![0, 1], vec![], false),
        (vec![1], vec![], true),
        (vec![0], vec![(0, 1), (2, 2)], true),
    ] {
        let m = Net(init, edges, None);
        let g = Graph::explore(&m, Mode::Terminal, Limits::default()).unwrap();
        assert_eq!(matches!(g.properties(&HIT)[0].1, Verdict::Verified), ok);
    }
    let m = Net(vec![0], vec![(0, 1)], None);
    assert!(matches!(
        Graph::explore(&m, Mode::Tlc, Limits::default())
            .unwrap()
            .properties(&HIT)[0]
            .1,
        Verdict::Violated(_)
    ));
}

#[test]
fn replay() {
    let m = Net(vec![0], vec![(0, 255), (0, 2), (2, 3), (3, 2)], None);
    let g = Graph::explore(&m, Mode::Terminal, Limits::default()).unwrap();
    let Verdict::Violated(mut t) = g.eventually(|s| *s == 1) else {
        panic!()
    };
    assert!(g.replay(&t));
    assert_eq!(t.prefix.len(), 1);
    assert_eq!(t.cycle.len(), 2);
    let j = g.trace_json(&t).unwrap();
    assert_eq!(
        serde_json::from_value::<Trace>(j["trace"].clone()).unwrap(),
        t
    );
    assert!(g.display(&t).unwrap().contains("Repeat"));
    t.cycle.pop();
    assert!(!g.replay(&t));
    t.cycle[0].1 = 99;
    assert!(!g.replay(&t));
}

#[test]
fn fairness() {
    let m = Net(vec![0], vec![(0, 2), (2, 0), (0, 1), (2, 255)], None);
    let g = Graph::explore(&m, Mode::Terminal, Limits::default()).unwrap();
    let hit = |s: &u8| *s == 1;
    let deliver = |_: &u8, a: &u8, _: &u8| *a == 1;
    let wf = Fairness::weak("deliver", deliver);
    let sf = Fairness::strong("deliver", deliver);
    assert!(matches!(
        g.fair_eventually(hit, &[wf]),
        Verdict::Violated(_)
    ));
    assert_eq!(g.fair_eventually(hit, &[sf]), Verdict::Verified);
    assert_eq!(
        g.fair_eventually(
            hit,
            &[Fairness::weak("impossible", |_, _, _| false).enabled(|_| true)]
        ),
        Verdict::Inconclusive(Reason::NoFairBehavior)
    );
    let m = Net(vec![0], vec![(0, 2), (2, 0), (0, 1), (2, 2)], None);
    let g = Graph::explore(&m, Mode::Terminal, Limits::default()).unwrap();
    let fs = [
        Fairness::strong("deliver", deliver),
        Fairness::weak("idle", |s, _, t| s == t),
    ];
    let Verdict::Violated(t) = g.fair_eventually(hit, &fs) else {
        panic!()
    };
    assert!(g.replay(&t) && g.fair(&t, &fs));
    assert!(t.cycle.iter().all(|&(i, _)| g.states()[i] == 2));
}

#[test]
fn ltl() {
    let m = Net(vec![0], vec![(0, 1), (1, 0)], None);
    let g = Graph::explore(&m, Mode::Terminal, Limits::default()).unwrap();
    let p = Formula::state("zero", |s: &u8| *s == 0);
    let q = !p.clone();
    let a = Formula::step("to1", |_, a: Option<&u8>, _| a == Some(&1));
    for f in [
        p.clone().until(q.clone()),
        q.clone().next(),
        p.clone().leads_to(q.clone()),
        p.clone().eventually().always(),
        a.eventually().always(),
        q.clone().release(q.clone().or(p.clone())),
        p.clone().weak_until(q.clone()),
    ] {
        assert_eq!(g.check(&f, &[]), Verdict::Verified);
    }
    for f in [
        p.clone().always().eventually(),
        q.clone().until(p.clone().next()),
        q.clone().release(p.clone()),
        p.clone().next(),
        Formula::constant(false),
    ] {
        let Verdict::Violated(t) = g.check(&f, &[]) else {
            panic!()
        };
        assert!(g.replay(&t));
        assert_eq!(g.holds(&t, &f), Some(false));
    }
}

#[test]
fn refinement() {
    let a = Net(vec![0], vec![(0, 1)], None);
    let c = Net(vec![0], vec![(0, 2), (2, 2), (2, 1)], None);
    let spec = Graph::explore(&a, Mode::Tlc, Limits::default()).unwrap();
    let g = Graph::explore(&c, Mode::Terminal, Limits::default()).unwrap();
    let map = |s: &u8| u8::from(*s == 1);
    let label = |_: &u8, a: Option<&u8>, _: &u8| a.copied().filter(|x| *x == 1);
    assert_eq!(
        g.simulates(&spec, map, label, |_, _| true),
        Verdict::Verified
    );
    for v in [
        g.simulates(&spec, |_| 1, label, |_, _| true),
        g.simulates(&spec, map, |_, a, _| a.copied(), |_, _| true),
        g.simulates(&spec, map, label, |s, _| *s != 2),
    ] {
        let Verdict::Violated(t) = v else { panic!() };
        assert!(g.replay(&t))
    }
    let af = spec
        .fairness_formula(&[Fairness::weak("decide", |_, _, _| true)])
        .unwrap();
    let progress = af
        .and(Formula::state("decided", |s: &u8| *s == 1).eventually())
        .pullback(map, label);
    assert!(matches!(g.check(&progress, &[]), Verdict::Violated(_)));
    assert_eq!(
        g.check(&progress, &[Fairness::weak("send", |_, a, _| *a == 1)]),
        Verdict::Verified
    );
}

#[test]
fn incomplete() {
    use std::sync::{Arc, atomic::AtomicBool};
    let m = Net(vec![0], vec![(0, 1)], None);
    let run = |m: &Net, limits| {
        verify(
            m,
            Mode::Terminal,
            limits,
            Scope::Modeled,
            "true",
            &Formula::constant(true),
            &[],
        )
    };
    for (l, r) in [
        (
            Limits {
                deadline: Some(std::time::Instant::now()),
                ..Default::default()
            },
            Reason::Timeout,
        ),
        (
            Limits {
                cancel: Some(Arc::new(AtomicBool::new(true))),
                ..Default::default()
            },
            Reason::Cancelled,
        ),
        (
            Limits {
                product_nodes: Some(0),
                ..Default::default()
            },
            Reason::Product,
        ),
        (
            Limits {
                depth: Some(0),
                ..Default::default()
            },
            Reason::Depth,
        ),
        (
            Limits {
                states: Some(1),
                ..Default::default()
            },
            Reason::States,
        ),
        (
            Limits {
                bytes: Some(1),
                ..Default::default()
            },
            Reason::Memory,
        ),
    ] {
        assert_eq!(run(&m, l).verdict, Verdict::Inconclusive(r))
    }
    assert_eq!(
        run(&Net(vec![0], vec![(0, 1)], Some(1)), Limits::default()).verdict,
        Verdict::Inconclusive(Reason::Boundary)
    );
    assert!(matches!(
        run(&Net(vec![], vec![], None), Limits::default()).verdict,
        Verdict::Inconclusive(Reason::Invalid(_))
    ));
    let g = Graph::explore(&m, Mode::Terminal, Limits::default()).unwrap();
    let mut p = Formula::constant(true);
    for _ in 0..260 {
        p = p.next()
    }
    assert!(matches!(
        g.check(&p, &[]),
        Verdict::Inconclusive(Reason::Unsupported(_))
    ));
    assert!(matches!(g.deadlocks(|_| false), Verdict::Violated(_)));
    assert!(matches!(g.reach(|_| false), Verdict::Unreachable));
    assert!(matches!(
        g.step_invariant(|_, _, _| false),
        Verdict::Violated(_)
    ));
}
#[test]
fn collisions() {
    use stateright::Model;
    #[derive(Clone, Eq, PartialEq)]
    struct Bad(u8);
    impl std::hash::Hash for Bad {
        fn hash<H: std::hash::Hasher>(&self, h: &mut H) {
            h.write_u8(0)
        }
    }
    struct M;
    impl Model for M {
        type State = Bad;
        type Action = ();
        fn init_states(&self) -> Vec<Bad> {
            vec![Bad(0)]
        }
        fn actions(&self, s: &Bad, a: &mut Vec<()>) {
            if s.0 < 100 {
                a.push(())
            }
        }
        fn next_state(&self, s: &Bad, _: ()) -> Option<Bad> {
            Some(Bad(s.0 + 1))
        }
    }
    let g = Graph::explore(&M, Mode::Terminal, Limits::default()).unwrap();
    assert_eq!(g.stats().states, 101);
    assert_eq!(g.eventually(|s| s.0 == 100), Verdict::Verified);
}
#[test]
fn parallel() {
    let m = Net(
        (0..200).collect(),
        (0..200).flat_map(|x| [(x, 0), (x, x), (x, 201)]).collect(),
        None,
    );
    let a = Graph::explore(&m, Mode::Tlc, Limits::default()).unwrap();
    let b = Graph::parallel(&m, Mode::Tlc, Limits::default(), 3).unwrap();
    assert_eq!(a.stats(), b.stats());
    assert_eq!(a.states(), b.states());
    for i in 0..a.stats().states {
        assert_eq!(
            serde_json::to_value(a.edges(i)).unwrap(),
            serde_json::to_value(b.edges(i)).unwrap()
        )
    }
}

#[test]
fn exhaustive_three_state_eventuality() {
    // Least fixed point P or (nonterminal and every successor in X).
    for graph in 0..512u16 {
        let edges: Vec<(u8, u8)> = (0..9)
            .filter(|k| graph & (1 << k) != 0)
            .map(|k| (k / 3, k % 3))
            .collect();
        for roots in 1..8u8 {
            let m = Net(
                (0..3).filter(|s| roots & (1 << s) != 0).collect(),
                edges.clone(),
                None,
            );
            let g = Graph::explore(&m, Mode::Terminal, Limits::default()).unwrap();
            for p in 0..8u8 {
                let mut good = p;
                for _ in 0..3 {
                    for s in 0..3 {
                        let mut succ = 0u8;
                        for &(x, y) in &edges {
                            if x == s {
                                succ |= 1 << y
                            }
                        }
                        if succ != 0 && succ & !good == 0 {
                            good |= 1 << s
                        }
                    }
                }
                let result = g.eventually(|s| p & (1 << s) != 0);
                match result {
                    Verdict::Verified => assert_eq!(roots & !good, 0),
                    Verdict::Violated(t) => {
                        assert_ne!(roots & !good, 0);
                        assert!(g.replay(&t));
                        assert!(
                            t.prefix
                                .iter()
                                .chain(&t.cycle)
                                .all(|&(s, _)| p & (1 << g.states()[s]) == 0)
                        )
                    }
                    other => panic!("{other:?}"),
                }
            }
        }
    }
}
#[test]
fn partial_graph_does_not_justify_a_pass() {
    // Even a known initial failure before cutoff is conservatively withheld here.
    let m = Net(vec![0], vec![(0, 2), (2, 3)], None);
    let v = verify(
        &m,
        Mode::Terminal,
        Limits {
            states: Some(1),
            ..Default::default()
        },
        Scope::Modeled,
        "bad at root",
        &Formula::state("nonzero", |s| *s != 0).always(),
        &[],
    );
    assert_eq!(v.verdict, Verdict::Inconclusive(Reason::States));
    assert!(v.complete_graph.is_none());
    let g = Graph::explore(&m, Mode::Terminal, Limits::default()).unwrap();
    let Verdict::Violated(t) = g.invariant(|s| *s != 0) else {
        panic!()
    };
    assert!(t.prefix.is_empty() && g.replay(&t));
}

#[test]
fn evidence() {
    let m = Net(vec![0], vec![(0, 2), (2, 1), (1, 3), (3, 3)], None);
    let g = Graph::explore(&m, Mode::Terminal, Limits::default()).unwrap();
    let p = Formula::state("one", |s: &u8| *s == 1);
    let f = p.clone().or(p).eventually();
    let j = g
        .evidence(&f, &[Fairness::strong("hit", |_, a, _| *a == 1)])
        .unwrap();
    assert_eq!(j["schema"], "stateright.graph/1");
    assert_eq!(j["fairness"][0]["enabled"][1], true);
    assert_eq!(j["formula"].as_array().unwrap().len(), 4);
    assert_eq!(
        g.ranking(|s| *s == 1).unwrap(),
        [Some(1), Some(0), None, None]
    );
    assert!(matches!(g.ranking(|_| false), Err(Verdict::Violated(_))));
}

#[test]
fn state_atoms_are_evaluated_once_per_state() {
    use std::{cell::Cell, rc::Rc};
    // Every state steps to every state, so each has 21 edges with stuttering.
    let n = 20;
    let edges = (0..n).flat_map(|s| (0..n).map(move |t| (s, t))).collect();
    let m = Net(vec![0], edges, None);
    let g = Graph::explore(&m, Mode::Tlc, Limits::default()).unwrap();
    let calls = Rc::new(Cell::new(0));
    let seen = calls.clone();
    let below = Formula::state("below", move |s: &u8| {
        seen.set(seen.get() + 1);
        *s < n
    });
    // Both polarities and several obligation sets share the evaluation.
    let p = below
        .clone()
        .leads_to(below.clone())
        .and(below.eventually());
    assert_eq!(g.check(&p, &[]), Verdict::Verified);
    assert_eq!(calls.get(), usize::from(n));
}

#[test]
fn assumptions_are_shared_between_formulas() {
    use std::{cell::Cell, rc::Rc};
    let m = Net(vec![0], vec![(0, 2), (2, 0), (0, 1), (1, 1)], None);
    let g = Graph::explore(&m, Mode::Terminal, Limits::default()).unwrap();
    let calls = Rc::new(Cell::new(0));
    let seen = calls.clone();
    let fs = [Fairness::strong("arrive", move |_, a: &u8, _| {
        seen.set(seen.get() + 1);
        *a == 1
    })];
    let at = |i| Formula::state("at", move |s: &u8| *s == i);
    let assuming = g.assuming(&fs);
    assert_eq!(assuming.check(&at(1).eventually()), Verdict::Verified);
    assert_eq!(calls.get(), g.stats().edges);
    assert_eq!(
        assuming.check_parallel(&at(1).eventually().always(), 2),
        Verdict::Verified
    );
    assert_eq!(calls.get(), g.stats().edges);
    let verdict = assuming.check(&at(0).always());
    assert!(matches!(&verdict, Verdict::Violated(t) if g.fair(t, &fs)));
    assert_eq!(verdict, g.check(&at(0).always(), &fs));

    let never = [Fairness::weak("never", |_, _, _| false).enabled(|_| true)];
    let assuming = g.assuming(&never);
    for _ in 0..2 {
        assert_eq!(
            assuming.check(&at(1).eventually()),
            Verdict::Inconclusive(Reason::NoFairBehavior)
        );
    }
}

/// The negation has more branches than are listed in advance.
#[test]
fn formulas_with_many_branches() {
    let n = 10;
    let ring = |n: u8| Net(vec![0], (0..n).map(|s| (s, (s + 1) % n)).collect(), None);
    let recurs = |i| {
        Formula::state("at", move |s: &u8| *s == i)
            .eventually()
            .always()
    };
    let not_all = || !Formula::all((0..n).map(recurs));
    let m = ring(n);
    let g = Graph::explore(&m, Mode::Terminal, Limits::default()).unwrap();
    let Verdict::Violated(t) = g.check(&not_all(), &[]) else {
        panic!()
    };
    assert!(g.replay(&t) && g.holds(&t, &not_all()) == Some(false));
    let m = ring(n - 1);
    let g = Graph::explore(&m, Mode::Terminal, Limits::default()).unwrap();
    assert_eq!(g.check(&not_all(), &[]), Verdict::Verified);
}
