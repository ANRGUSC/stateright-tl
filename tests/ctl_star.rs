#![cfg(feature = "temporal")]
mod common;
use common::Net;
use stateright::temporal::*;
use std::sync::{
    Arc,
    atomic::{AtomicBool, Ordering},
};

fn at(s: u8) -> CtlStar<u8> {
    CtlStar::state("location", move |&v| v == s)
}

#[test]
fn one_future_must_satisfy_both_obligations() {
    // At 0 both futures are still available. Once we choose, we can't switch.
    let m = Net(vec![0], vec![(0, 1), (0, 2)], None);
    let g = Graph::explore(&m, Mode::Terminal, Limits::default()).unwrap();
    let p = at(1).eventually();
    let q = at(2).eventually();
    let split = p.clone().exists().and(q.clone().exists());
    assert_eq!(g.check_ctl_star(&split), Verdict::Verified);
    let same = p.clone().and(q.clone()).exists();
    assert_eq!(g.ctl_star_labels(&same).unwrap(), [false, false, false]);
    assert_eq!(g.check_ctl_star(&p.or(q).forall()), Verdict::Verified);
    // Every path eventually loses the option of visiting both branches.
    assert_eq!(
        g.check_ctl_star(&(!split).eventually().forall()),
        Verdict::Verified
    );
}

#[test]
fn nested_quantification_with_multiple_buchi_sets() {
    // From 0 alternate between 1 and 2 forever while retaining a way to exit.
    let m = Net(
        vec![0, 3],
        vec![(0, 1), (1, 0), (0, 2), (2, 0), (0, 3)],
        None,
    );
    let g = Graph::explore(&m, Mode::Terminal, Limits::default()).unwrap();
    let live = at(1).eventually().always().and(at(2).eventually().always());
    let exit = at(3).eventually().exists().always();
    let f = live.and(exit).exists();
    assert_eq!(g.ctl_star_labels(&f).unwrap(), [true, false, true, true]);
    let Verdict::Violated(t) = g.check_ctl_star(&f) else {
        panic!()
    };
    assert_eq!(g.states()[t.start], 3);
    assert!(g.replay(&t));
}

#[test]
fn all_paths_match_ltl_over_every_three_state_relation() {
    let p = Formula::state("one", |&x: &u8| x == 1);
    let q = Formula::state("two", |&x: &u8| x == 2);
    let formulas = [
        (
            p.clone()
                .eventually()
                .always()
                .or(q.clone().always().eventually()),
            at(1).eventually().always().or(at(2).always().eventually()),
        ),
        (
            p.clone()
                .next()
                .weak_until(q.clone())
                .and(q.clone().release(p.clone().eventually())),
            at(1)
                .next()
                .weak_until(at(2))
                .and(at(2).release(at(1).eventually())),
        ),
        (p.leads_to(q), at(1).leads_to(at(2))),
    ];
    for mask in 0..512 {
        let m = Net(
            vec![0],
            (0..9)
                .filter(|i| mask & (1 << i) != 0)
                .map(|i| (i / 3, i % 3))
                .collect(),
            None,
        );
        for mode in [Mode::Terminal, Mode::Tlc] {
            let g = Graph::explore(&m, mode, Limits::default()).unwrap();
            for (linear, star) in &formulas {
                let expected = match g.check(linear, &[]) {
                    Verdict::Verified => true,
                    Verdict::Violated(_) => false,
                    v => panic!("{v:?}"),
                };
                assert_eq!(
                    g.ctl_star_labels(&star.clone().forall()).unwrap()[0],
                    expected,
                    "{mask} {mode:?}"
                );
                assert_ne!(
                    g.ctl_star_labels(&(!star.clone()).exists()).unwrap()[0],
                    expected
                );
            }
        }
    }
}

#[test]
fn malformed_and_bounded_searches_never_certify() {
    let m = Net(vec![0], vec![(0, 1)], None);
    let f = at(1).eventually().exists();
    for limits in [
        Limits {
            product_edges: Some(0),
            ..Default::default()
        },
        Limits {
            product_nodes: Some(1),
            ..Default::default()
        },
    ] {
        let g = Graph::explore(&m, Mode::Terminal, limits).unwrap();
        assert_eq!(g.check_ctl_star(&f), Verdict::Inconclusive(Reason::Product));
    }
    let cancel = Arc::new(AtomicBool::new(false));
    let g = Graph::explore(
        &m,
        Mode::Terminal,
        Limits {
            cancel: Some(cancel.clone()),
            ..Default::default()
        },
    )
    .unwrap();
    assert!(matches!(
        g.check_ctl_star(&at(1).next()),
        Verdict::Inconclusive(Reason::Invalid(_))
    ));
    let deep = (0..300).fold(at(0), |a, _| a.next()).exists();
    assert!(matches!(
        g.check_ctl_star(&deep),
        Verdict::Inconclusive(Reason::Unsupported(_))
    ));
    cancel.store(true, Ordering::Relaxed);
    assert_eq!(
        g.check_ctl_star(&f),
        Verdict::Inconclusive(Reason::Cancelled)
    );
}
