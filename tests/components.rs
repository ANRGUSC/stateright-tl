#![cfg(feature = "temporal")]
mod common;
use common::Net;
use stateright::temporal::*;
#[test]
fn partitions() {
    for bits in 0..512 {
        let edges = (0..9)
            .filter(|i| bits & (1 << i) != 0)
            .map(|i| (i / 3, i % 3))
            .collect();
        let m = Net(vec![0, 1, 2], edges, None);
        let g = Graph::explore(&m, Mode::Terminal, Limits::default()).unwrap();
        let mut r = [[false; 3]; 3];
        for (i, row) in r.iter_mut().enumerate() {
            row[i] = true;
            for e in g.edges(i) {
                row[e.to] = true;
            }
        }
        for k in 0..3 {
            for i in 0..3 {
                for j in 0..3 {
                    r[i][j] |= r[i][k] && r[k][j];
                }
            }
        }
        let labels = (0..3)
            .map(|i| (0..3).find(|&j| r[i][j] && r[j][i]).unwrap())
            .collect::<Vec<_>>();
        for w in [1, 2, 3, 8] {
            assert_eq!(g.components(w).unwrap(), labels);
        }
    }
}
#[test]
fn queries() {
    let m = Net(vec![0], vec![(0, 1), (1, 2)], None);
    let g = Graph::explore(&m, Mode::Terminal, Limits::default()).unwrap();
    let jobs = (0..6)
        .map(|i| {
            move |g: &Graph<Net>| g.check(&Formula::state("p", move |x| *x == i).eventually(), &[])
        })
        .collect::<Vec<_>>();
    assert_eq!(g.batch(3, &jobs), g.batch(1, &jobs));
    assert!(g.batch(0, &jobs).is_err());
}

#[test]
fn parallel_avoiding_paths() {
    for bits in 0..512 {
        let edges = (0..9)
            .filter(|i| bits & (1 << i) != 0)
            .map(|i| (i / 3, i % 3))
            .collect();
        let m = Net(
            if bits % 2 == 0 { vec![0] } else { vec![0, 2] },
            edges,
            None,
        );
        let g = Graph::explore(&m, Mode::Terminal, Limits::default()).unwrap();
        for mask in 0..8 {
            let p = |s: &u8| mask & (1 << s) != 0;
            let verdict = g.parallel_eventually(3, p);
            assert_eq!(
                matches!(verdict, Verdict::Verified),
                matches!(g.eventually(p), Verdict::Verified)
            );
            if let Verdict::Violated(t) = verdict {
                assert!(g.replay(&t) && !t.cycle.is_empty());
                assert!(
                    t.prefix
                        .iter()
                        .chain(&t.cycle)
                        .all(|&(i, _)| !p(&g.states()[i]))
                );
            } else {
                assert_eq!(verdict, Verdict::Verified);
            }
        }
    }
}

#[test]
fn parallel_fairness_keeps_enabling_exits() {
    let m = Net(
        vec![0],
        vec![
            (0, 2),
            (0, 4),
            (2, 3),
            (3, 2),
            (2, 1),
            (3, 3),
            (4, 4),
            (4, 1),
        ],
        None,
    );
    let g = Graph::explore(&m, Mode::Tlc, Limits::default()).unwrap();
    let fs = [
        Fairness::strong("exit", |_, a, _| *a == 1),
        Fairness::weak("service", |_, _, _| true),
    ];
    let f = Formula::state("done", |s| *s == 1).always().eventually();
    for workers in [1, 2, 3, 8] {
        let v = g.check_parallel(&f, &fs, workers);
        let Verdict::Violated(t) = &v else {
            panic!("{v:?}");
        };
        assert!(g.replay(t) && g.fair(t, &fs));
        assert!(t.cycle.iter().all(|&(i, _)| g.states()[i] == 3));
        assert_eq!(g.check_parallel(&f, &fs, workers), v);
        assert_eq!(
            g.check_parallel(
                &f,
                &[Fairness::weak("impossible", |_, _, _| false).enabled(|_| true)],
                workers
            ),
            Verdict::Inconclusive(Reason::NoFairBehavior)
        );
    }
    assert!(matches!(
        g.check_parallel(&f, &fs, 0),
        Verdict::Inconclusive(Reason::Invalid(_))
    ));
}
