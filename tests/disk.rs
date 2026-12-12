#![cfg(feature = "temporal-disk")]
mod common;
use common::Net;
use serde::{Deserialize, Serialize};
use stateright::{temporal::*, Model};
use std::hash::Hash;

#[test]
fn resume_and_reject() {
    let path = std::env::temp_dir().join(format!("sr-test-{}.db", std::process::id()));
    let _ = std::fs::remove_file(&path);
    let model = Net(
        vec![0, 0],
        vec![(0, 255), (0, 2), (0, 2), (2, 3), (3, 1)],
        None,
    );
    let run = |mode, l, rev| DiskGraph::explore(&model, mode, l, &path, rev, 1);
    let cap = Limits {
        states: Some(2),
        ..Limits::default()
    };
    assert_eq!(
        run(Mode::Terminal, cap.clone(), "1").err(),
        Some(Reason::States)
    );
    assert_eq!(
        rusqlite::Connection::open(&path)
            .unwrap()
            .query_row("SELECT head FROM checkpoint", [], |r| r.get::<_, usize>(0))
            .unwrap(),
        1
    );
    assert!(run(Mode::Tlc, Limits::default(), "1").is_err());
    assert!(run(Mode::Terminal, Limits::default(), "2").is_err());
    let mut disk = run(Mode::Terminal, Limits::default(), "1").unwrap();
    assert_eq!(disk.edge_at((0, 1)).unwrap(), (1, Some(2)));
    assert_eq!(disk.eventually(|x| *x == 1), Verdict::Verified);
    let ram = Graph::explore(&model, Mode::Terminal, Limits::default()).unwrap();
    assert_eq!(disk.invariant(|x| *x != 3), ram.invariant(|x| *x != 3));
    assert_eq!(disk.eventually(|_| false), ram.eventually(|_| false));
    disk.audit().unwrap();
    drop(disk);
    let other = Net(vec![0], vec![(0, 1)], None);
    assert!(DiskGraph::explore(&other, Mode::Terminal, Limits::default(), &path, "1", 1).is_err());
    assert_eq!(run(Mode::Terminal, cap, "1").err(), Some(Reason::States));
    let db = rusqlite::Connection::open(&path).unwrap();
    db.execute("DELETE FROM edges WHERE src=1", []).unwrap();
    drop(db);
    assert!(run(Mode::Terminal, Limits::default(), "1").is_err());
    std::fs::remove_file(path).unwrap();
}

#[test]
fn disk_agrees_on_small_graphs() {
    for mask in 0..16 {
        let edges = (0..4)
            .filter(|i| mask & (1 << i) != 0)
            .map(|i| (i / 2, i % 2))
            .collect::<Vec<_>>();
        for roots in [vec![0], vec![1], vec![0, 1]] {
            let m = Net(roots, edges.clone(), None);
            for mode in [Mode::Terminal, Mode::Tlc] {
                let g = Graph::explore(&m, mode, Limits::default()).unwrap();
                let mut d =
                    DiskGraph::explore(&m, mode, Limits::default(), ":memory:", "test", 3).unwrap();
                d.audit().unwrap();
                for bits in 0..4 {
                    let p = |v: &u8| bits & (1 << v) != 0;
                    let verdict = d.eventually(p);
                    assert_eq!(g.eventually(p), verdict);
                    if let Verdict::Violated(mut trace) = verdict {
                        assert!(d.replay(&trace).unwrap());
                        trace.cycle[0].1 = usize::MAX;
                        assert!(!d.replay(&trace).unwrap());
                    }
                    assert_eq!(g.invariant(p), d.invariant(p));
                }
            }
        }
    }
}

#[derive(Eq, PartialEq, Serialize, Deserialize)]
struct Key(u8);
impl Hash for Key {
    fn hash<H: std::hash::Hasher>(&self, h: &mut H) {
        0u8.hash(h)
    }
}
struct Chain;
impl Model for Chain {
    type State = Key;
    type Action = ();
    fn init_states(&self) -> Vec<Key> {
        vec![Key(0)]
    }
    fn actions(&self, _: &Key, out: &mut Vec<()>) {
        out.push(())
    }
    fn next_state(&self, x: &Key, _: ()) -> Option<Key> {
        Some(Key((x.0 + 1) % 10))
    }
}
#[test]
fn exact_disk_collision() {
    let mut d = DiskGraph::explore(
        &Chain,
        Mode::Terminal,
        Limits::default(),
        ":memory:",
        "collision",
        10,
    )
    .unwrap();
    assert_eq!(d.stats().states, 10);
    assert_eq!(d.eventually(|x| x.0 == 8), Verdict::Verified);
}

#[test]
fn disk_streett_subcycle_and_limits() {
    let m = Net(
        vec![0],
        vec![(0, 2), (2, 0), (0, 1), (2, 2), (0, 255)],
        None,
    );
    let g =
        DiskGraph::explore(&m, Mode::Terminal, Limits::default(), ":memory:", "v1", 10).unwrap();
    let f = Formula::state("hit", |s| *s == 1).eventually();
    let fs = [
        Fairness::strong("exit", |_, a, _| *a == 1),
        Fairness::weak("idle", |s, _, t| s == t),
    ];
    let Verdict::Violated(t) = g.check(&f, &fs) else {
        panic!("missed subcycle")
    };
    assert!(g.replay(&t).unwrap());
    let ram = Graph::explore(&m, Mode::Terminal, Limits::default()).unwrap();
    assert!(ram.fair(&t, &fs));
    assert!(t.cycle.iter().all(|&(s, _)| ram.states()[s] == 2));
    assert_eq!(
        g.check(
            &f,
            &[Fairness::weak("impossible", |_, _, _| false).enabled(|_| true)]
        ),
        Verdict::Inconclusive(Reason::NoFairBehavior)
    );
    assert_eq!(g.check(&Formula::constant(true), &fs), Verdict::Verified);
    for limits in [
        Limits {
            product_nodes: Some(1),
            ..Default::default()
        },
        Limits {
            product_edges: Some(0),
            ..Default::default()
        },
    ] {
        let cut = DiskGraph::explore(&m, Mode::Terminal, limits, ":memory:", "v1", 10).unwrap();
        assert_eq!(cut.check(&f, &[]), Verdict::Inconclusive(Reason::Product));
    }
}
#[test]
fn disk_tour_multiple_labels() {
    let m = Net(vec![0, 3], vec![(0, 1), (1, 0), (0, 2), (2, 0)], None);
    let fs = [
        Fairness::strong("first", |_, a, _| *a == 1),
        Fairness::strong("second", |_, a, _| *a == 2),
    ];
    let p = Formula::state("terminal", |s| *s == 3).eventually();
    let g =
        DiskGraph::explore(&m, Mode::Terminal, Limits::default(), ":memory:", "v1", 10).unwrap();
    let Verdict::Violated(t) = g.check(&p, &fs) else {
        panic!("missing tour")
    };
    assert!(t.cycle.len() >= 4 && g.replay(&t).unwrap());
}
