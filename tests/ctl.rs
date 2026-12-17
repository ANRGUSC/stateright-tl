#![cfg(feature = "temporal")]
mod common;
use common::Net;
use stateright::temporal::*;
use std::{
    cell::Cell,
    rc::Rc,
    sync::{
        Arc,
        atomic::{AtomicBool, Ordering},
    },
};

#[test]
fn losing_recovery_is_a_replayable_prefix() {
    // A second initial state can enter the trap sooner than the first.
    let m = Net(
        vec![0, 4],
        vec![(0, 1), (1, 2), (1, 0), (4, 2), (4, 0)],
        None,
    );
    let g = Graph::explore(&m, Mode::Terminal, Limits::default()).unwrap();
    let recover = Ctl::state("healthy", |&s| s == 0).ef();
    let labels = g.ctl_labels(&recover).unwrap();
    assert_eq!(labels, [true, true, true, false]);
    let result = g.check_ctl(&recover.ag());
    assert_eq!(result, g.always_reachable(|&s| s == 0));
    let Verdict::Violated(t) = result else {
        panic!()
    };
    assert!(g.replay(&t));
    assert_eq!(g.states()[t.start], 4);
    assert_eq!(t.prefix, [(t.start, 0)]);
    assert!(t.cycle.is_empty());
}

#[test]
fn possible_recovery_does_not_imply_progress() {
    let m = Net(vec![0], vec![(0, 0), (0, 1), (1, 0)], None);
    let g = Graph::explore(&m, Mode::Terminal, Limits::default()).unwrap();
    let healthy = Ctl::state("healthy", |&s| s == 1);
    assert_eq!(g.check_ctl(&healthy.clone().ef().ag()), Verdict::Verified);
    assert_eq!(
        g.check_ctl(&healthy.clone().af().ag()),
        Verdict::Violated(Trace {
            start: 0,
            prefix: vec![],
            cycle: vec![]
        })
    );
    assert_eq!(g.check_ctl(&(!healthy.clone()).eg()), Verdict::Verified);
    assert_eq!(
        g.check_ctl(&healthy.clone().ex().ag().ef()),
        Verdict::Violated(Trace {
            start: 0,
            prefix: vec![],
            cycle: vec![]
        })
    );
    assert_eq!(
        g.check_ctl(&healthy.clone().implies((!healthy).ax()).ag()),
        Verdict::Verified
    );
}

#[test]
fn parallel_edges_completion_and_multiple_roots() {
    let m = Net(vec![0, 1], vec![(0, 1), (0, 1)], None);
    let p = Ctl::state("one", |&s| s == 1);
    for mode in [Mode::Terminal, Mode::Tlc] {
        let g = Graph::explore(&m, mode, Limits::default()).unwrap();
        assert_eq!(g.ctl_labels(&p.clone().ex()).unwrap(), [true, true]);
        for expr in [p.clone().ax(), p.clone().af()] {
            assert_eq!(g.ctl_labels(&expr).unwrap(), [mode == Mode::Terminal, true]);
        }
        let Verdict::Violated(t) = g.check_ctl(&!p.clone()) else {
            panic!()
        };
        assert!(g.replay(&t));
        assert_eq!(t.start, 1);
    }
}

#[test]
fn formula_sharing_is_by_identity() {
    let m = Net(vec![0, 1], vec![], None);
    let g = Graph::explore(&m, Mode::Terminal, Limits::default()).unwrap();
    let counter = Rc::new(Cell::new(0));
    let seen = counter.clone();
    let p = Ctl::state("x", move |&s| {
        seen.set(seen.get() + 1);
        s == 0
    });
    assert_eq!(p.atom_name(), Some("x"));
    let q = Ctl::state("x", |&s| s == 1);
    let mut f = p.or(q);
    for _ in 0..64 {
        f = f.clone().and(f);
    }
    assert_eq!(g.check_ctl(&f), Verdict::Verified);
    assert_eq!(counter.get(), 2);
}

#[test]
fn interruption_is_inconclusive() {
    let m = Net(vec![0], vec![], None);
    let cancel = Arc::new(AtomicBool::new(false));
    let limits = Limits {
        cancel: Some(cancel.clone()),
        ..Limits::default()
    };
    let g = Graph::explore(&m, Mode::Terminal, limits).unwrap();
    let p = Ctl::state("halt", move |_| {
        cancel.store(true, Ordering::Relaxed);
        true
    });
    assert_eq!(g.check_ctl(&p), Verdict::Inconclusive(Reason::Cancelled));
    assert_eq!(g.ctl_labels(&p), Err(Reason::Cancelled));
}

// Independent synchronous Kleene iteration. Unlike the checker, this scans
// forward rows repeatedly, without predecessor counts, sharing or duality.
fn fix(mut x: u8, step: impl Fn(u8) -> u8) -> u8 {
    loop {
        let next = step(x);
        if next == x {
            return x;
        }
        x = next;
    }
}

fn atom(mask: u8) -> Ctl<u8> {
    Ctl::state("p", move |&s: &u8| mask & (1u8 << s) != 0)
}

#[test]
fn differential_all_three_state_relations() {
    for mask in 0..512 {
        let edges = (0..9)
            .filter(|i| mask & (1 << i) != 0)
            .map(|i| (i / 3, i % 3))
            .collect();
        let m = Net(vec![0, 1, 2], edges, None);
        for mode in [Mode::Terminal, Mode::Tlc] {
            let g = Graph::explore(&m, mode, Limits::default()).unwrap();
            let pre = |goal: u8, all: bool| {
                (0..3).fold(0, |set, i| {
                    let ok = |e: &Edge<u8>| goal & (1 << e.to) != 0;
                    let live = if all {
                        g.edges(i).iter().all(ok)
                    } else {
                        g.edges(i).iter().any(ok)
                    };
                    set | ((live as u8) << i)
                })
            };
            let check = |f: Ctl<u8>, expected| {
                let labels = g.ctl_labels(&f).unwrap();
                let actual = labels
                    .iter()
                    .enumerate()
                    .fold(0u8, |v, (i, &x)| v | ((x as u8) << i));
                assert_eq!(actual, expected, "relation {mask} in {mode:?}");
            };
            for p in 0u8..8 {
                check(atom(p).ex(), pre(p, false));
                check(atom(p).ax(), pre(p, true));
                check(atom(p).eg(), fix(7, |s| p & pre(s, false)));
                check(atom(p).ag(), fix(7, |s| p & pre(s, true)));
                check(atom(p).ef(), fix(0, |s| p | pre(s, false)));
                check(atom(p).af(), fix(0, |s| p | pre(s, true)));
                assert_eq!(
                    g.check_ctl(&atom(p).ef().ag()),
                    g.always_reachable(|&s| p & (1 << s) != 0)
                );
                for q in 0u8..8 {
                    check(atom(p).eu(atom(q)), fix(0, |s| q | (p & pre(s, false))));
                    check(atom(p).au(atom(q)), fix(0, |s| q | (p & pre(s, true))));
                }
            }
        }
    }
}

// Cross-check the CTL* Büchi backend against CTL fixed points, including
// nested quantifiers and satisfaction at non-initial states.
#[test]
fn nested_ctl_and_ctl_star_agree() {
    let p = atom(2);
    let q = atom(4);
    let a = CtlStar::state("p", |&s: &u8| s == 1);
    let b = CtlStar::state("q", |&s: &u8| s == 2);
    let cases = [
        (
            p.clone().ef().ag(),
            a.clone().eventually().exists().always().forall(),
        ),
        (
            q.clone().eg().af(),
            b.clone().always().exists().eventually().forall(),
        ),
        (
            p.clone().ax().eu(q.clone().ex()),
            a.clone()
                .next()
                .forall()
                .until(b.clone().next().exists())
                .exists(),
        ),
        (
            p.clone().ef().au(q.clone().eg()),
            a.clone()
                .eventually()
                .exists()
                .until(b.clone().always().exists())
                .forall(),
        ),
        (
            p.af().or(q.ag()).ex(),
            a.eventually()
                .forall()
                .or(b.always().forall())
                .next()
                .exists(),
        ),
    ];
    for mask in 0..512 {
        let edges = (0..9)
            .filter(|i| mask & (1 << i) != 0)
            .map(|i| (i / 3, i % 3))
            .collect();
        let m = Net(vec![0], edges, None);
        for mode in [Mode::Terminal, Mode::Tlc] {
            let g = Graph::explore(&m, mode, Limits::default()).unwrap();
            for (i, (ctl, star)) in cases.iter().enumerate() {
                assert_eq!(
                    g.ctl_labels(ctl).unwrap(),
                    g.ctl_star_labels(star).unwrap(),
                    "relation {mask}, {mode:?}, formula {i}"
                );
            }
        }
    }
}
