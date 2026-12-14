//! Pin the legacy API's behavior. These tests record misses, not expected temporal semantics.
mod common;
use common::Net;
use stateright::{Checker, Model};
#[test]
fn legacy_cycles() {
    for edges in [vec![(0, 0)], vec![(0, 2), (2, 0), (2, 1)]] {
        let n = Net(vec![0], edges, None);
        assert!(n
            .clone()
            .checker()
            .threads(1)
            .spawn_bfs()
            .join()
            .discovery("hit")
            .is_none());
        assert!(n
            .checker()
            .threads(1)
            .spawn_dfs()
            .join()
            .discovery("hit")
            .is_none());
    }
}
#[test]
fn legacy_join() {
    let n = Net(vec![0], vec![(0, 1), (0, 2), (1, 3), (2, 3)], None);
    assert!(n
        .clone()
        .checker()
        .threads(1)
        .spawn_bfs()
        .join()
        .discovery("hit")
        .is_none());
    let mut reversed = n;
    reversed.1.swap(0, 1);
    assert!(reversed
        .checker()
        .threads(1)
        .spawn_bfs()
        .join()
        .discovery("hit")
        .is_some());
}
#[test]
fn legacy_limits() {
    let n = Net(vec![0], vec![(0, 1)], Some(1));
    assert!(n.checker().spawn_bfs().join().discovery("hit").is_some());
    let n = Net(vec![0], vec![(0, 2)], None);
    n.checker()
        .target_max_depth(2)
        .spawn_bfs()
        .join()
        .assert_properties();
}
