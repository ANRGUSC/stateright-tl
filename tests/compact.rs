#![cfg(feature = "temporal")]
mod common;
use common::Net;
use stateright::temporal::*;
use std::sync::{
    Arc,
    atomic::{AtomicBool, Ordering},
};

fn same<M: stateright::Model>(a: &Graph<'_, M>, b: &Graph<'_, M>)
where
    M::State: Eq + std::fmt::Debug,
    M::Action: Eq + std::fmt::Debug,
{
    assert_eq!(a.stats(), b.stats());
    assert_eq!(a.mode(), b.mode());
    assert_eq!(a.initial(), b.initial());
    assert_eq!(a.states(), b.states());
    for i in 0..a.states().len() {
        assert_eq!(a.terminal(i), b.terminal(i));
        assert_eq!(a.edges(i).len(), b.edges(i).len());
        for (x, y) in a.edges(i).iter().zip(b.edges(i)) {
            assert_eq!((x.to, x.index, &x.action), (y.to, y.index, &y.action));
        }
    }
}

#[test]
fn all_three_state_digraphs() {
    for mask in 0u32..512 {
        let rows: Vec<Vec<usize>> = (0..3)
            .map(|i| (0..3).filter(|j| mask & (1 << (3 * i + j)) != 0).collect())
            .collect();
        let table = BfsTable(&rows);
        for mode in [Mode::Terminal, Mode::Tlc] {
            let g = Graph::explore(&table, mode, Limits::default()).unwrap();
            let native = CompactGraph::explore(&table, mode, Limits::default(), 1, 1).unwrap();
            let direct = table.import(mode, Limits::default());
            assert_eq!(direct.is_ok(), g.states() == [0, 1, 2]);
            for bits in 0u32..8 {
                let p = move |i: &usize| bits & (1 << *i) != 0;
                let ag = Ctl::state("mask", p).ag();
                let labels = g.ctl_labels(&ag).unwrap();
                for c in std::iter::once(&native).chain(direct.iter()) {
                    assert_eq!(c.ag_labels(p).unwrap(), labels);
                    assert_eq!(c.invariant(p), g.invariant(p));
                    if let Verdict::Violated(t) = c.invariant(p) {
                        assert!(g.replay(&t));
                    }
                }
            }
            same(&g, &native.into_graph());
            if let Ok(c) = direct {
                same(&g, &c.into_graph());
            }
        }
    }
}

#[test]
fn duplicate_roots_disabled_actions_parallel_edges_and_fair_cycles() {
    let m = Net(
        vec![0, 0, 2],
        vec![(0, 255), (0, 2), (0, 2), (2, 2), (2, 3)],
        None,
    );
    for mode in [Mode::Terminal, Mode::Tlc] {
        let g = Graph::explore(&m, mode, Limits::default()).unwrap();
        let c = CompactGraph::explore(&m, mode, Limits::default(), 0, 0).unwrap();
        assert_eq!(c.initial(), [0, 1]);
        assert_eq!(c.transitions(0), [(1, 1), (1, 2)]);
        assert!(c.transitions(2).is_empty());
        let restored = c.into_graph();
        same(&g, &restored);
        let f = Formula::state("impossible", |s: &u8| *s == 9).eventually();
        let fs = [
            Fairness::weak("exit", |_, a: &u8, _| *a == 3),
            Fairness::strong("go", |_, a: &u8, _| *a == 2),
        ];
        let v = restored.check(&f, &fs);
        assert_eq!(v, g.check(&f, &fs));
        let Verdict::Violated(t) = v else {
            panic!("missing fair counterexample")
        };
        assert!(restored.replay(&t) && restored.fair(&t, &fs));
        let ctl = Ctl::state("three", |s: &u8| *s == 3).ef().ag();
        let cert = restored.ctl_certificate(&ctl).unwrap();
        assert_eq!(
            g.ctl_problem(&ctl).unwrap().validate(&cert).unwrap(),
            g.ctl_labels(&ctl).unwrap()
        );
    }
}

#[test]
fn logical_cutoffs_and_completion() {
    let rows = vec![vec![1, 1, 2], vec![3], vec![3], vec![]];
    let table = BfsTable(&rows);
    for mode in [Mode::Terminal, Mode::Tlc] {
        let g = Graph::explore(&table, mode, Limits::default()).unwrap();
        let stats = g.stats();
        let c = table.import(mode, Limits::default()).unwrap();
        assert_eq!(c.transitions(0), [(1, 0), (1, 1), (2, 2)]);
        assert_eq!(c.invariant(|s| *s != 3), g.invariant(|s| *s != 3));
        same(&g, &c.into_graph());
        for n in 0..=stats.logical_bytes + 1 {
            for lim in [
                Limits {
                    bytes: Some(n),
                    ..Default::default()
                },
                Limits {
                    edges: Some(n),
                    ..Default::default()
                },
                Limits {
                    states: Some(n),
                    ..Default::default()
                },
                Limits {
                    depth: Some(n),
                    ..Default::default()
                },
            ] {
                let want = Graph::explore(&table, mode, lim.clone()).map(|g| g.stats());
                assert_eq!(table.import(mode, lim.clone()).map(|g| g.stats()), want);
                assert_eq!(
                    CompactGraph::explore(&table, mode, lim, 4, 5).map(|g| g.stats()),
                    want
                );
            }
        }
    }
}
#[test]
fn rejection_and_interruption() {
    for rows in [
        vec![],
        vec![vec![], vec![]],
        vec![vec![2], vec![], vec![]],
        vec![vec![usize::MAX]],
    ] {
        assert!(matches!(
            BfsTable(&rows).import(Mode::Terminal, Limits::default()),
            Err(Reason::Invalid(_))
        ));
    }
    let m = Net(vec![0], vec![(0, 1)], Some(1));
    assert_eq!(
        CompactGraph::explore(&m, Mode::Terminal, Limits::default(), 0, 0).err(),
        Some(Reason::Boundary)
    );
    let rows = vec![vec![0]];
    let table = BfsTable(&rows);
    let cancel = Arc::new(AtomicBool::new(false));
    let limits = Limits {
        cancel: Some(cancel.clone()),
        ..Default::default()
    };
    let c = table.import(Mode::Terminal, limits.clone()).unwrap();
    cancel.store(true, Ordering::Relaxed);
    assert_eq!(c.ag_labels(|_| true), Err(Reason::Cancelled));
    assert_eq!(
        c.invariant(|_| true),
        Verdict::Inconclusive(Reason::Cancelled)
    );
    assert_eq!(
        table.import(Mode::Terminal, limits).err(),
        Some(Reason::Cancelled)
    );
    assert_eq!(
        table
            .import(
                Mode::Terminal,
                Limits {
                    deadline: Some(std::time::Instant::now()),
                    ..Default::default()
                }
            )
            .err(),
        Some(Reason::Timeout)
    );
}
