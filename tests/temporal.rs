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
