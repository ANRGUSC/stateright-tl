//! Exercise upstream's cycle-aware search through the default API.
mod common;
use common::Net;
use stateright::{Checker, Model};

fn check_avoiding_paths(n: Net, expected: &[u8], loop_start: Option<usize>) {
    let bfs = n.clone().checker().threads(1).spawn_bfs().join();
    let dfs = n.checker().threads(1).spawn_dfs().join();
    for path in [bfs.discovery("hit"), dfs.discovery("hit")] {
        let path = path.expect("missing eventuality counterexample");
        assert_eq!(path.loop_start(), loop_start);
        assert_eq!(path.into_states(), expected);
    }
}

#[test]
fn avoiding_cycles() {
    check_avoiding_paths(Net(vec![0], vec![(0, 0)], None), &[0, 0], Some(0));
    check_avoiding_paths(
        Net(vec![0], vec![(0, 2), (2, 0), (2, 1)], None),
        &[0, 2, 0],
        Some(0),
    );
}

#[test]
fn unsatisfied_join_in_either_order() {
    let mut n = Net(vec![0], vec![(0, 1), (0, 2), (1, 3), (2, 3)], None);
    check_avoiding_paths(n.clone(), &[0, 2, 3], None);
    n.1.swap(0, 1);
    check_avoiding_paths(n, &[0, 2, 3], None);
}

#[test]
fn upstream_limits() {
    let n = Net(vec![0], vec![(0, 1)], Some(1));
    assert!(n.checker().spawn_bfs().join().discovery("hit").is_some());
    let n = Net(vec![0], vec![(0, 2)], None);
    n.checker()
        .target_max_depth(2)
        .spawn_bfs()
        .join()
        .assert_properties();
}
