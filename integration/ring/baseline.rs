mod model;
use model::Ring;
use stateright::{Checker, Model};

fn main() {
    for resets in [false, true] {
        for bfs in [true, false] {
            let b = Ring { resets }.checker().threads(1);
            let found = if bfs {
                b.spawn_bfs().join().discoveries()
            } else {
                b.spawn_dfs().join().discoveries()
            };
            assert!(found.is_empty(), "{found:?}");
            let order = if bfs { "BFS" } else { "DFS" };
            let checks = if cfg!(feature = "pr") {
                "range, F P, GF P"
            } else {
                "range, F P"
            };
            println!("{order} resets={resets}: no violations reported for {checks}");
        }
    }
}
