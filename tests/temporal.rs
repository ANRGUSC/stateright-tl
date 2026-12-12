#![cfg(feature = "temporal")]
mod common;
use common::Net;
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
        assert_eq!(matches!(g.properties()[0].1, Verdict::Verified), ok);
    }
    let m = Net(vec![0], vec![(0, 1)], None);
    assert!(matches!(
        Graph::explore(&m, Mode::Tlc, Limits::default())
            .unwrap()
            .properties()[0]
            .1,
        Verdict::Violated(_)
    ));
}
