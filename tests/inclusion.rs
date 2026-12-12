#![cfg(feature = "temporal")]
mod common;
use common::Net;
use stateright::temporal::*;

#[test]
fn nondeterministic_inclusion() {
    // One system chooses the suffix at the second letter, the other guesses
    // it at the first. They have equal languages despite the different choices.
    let left = Net(vec![0], vec![(0, 1), (1, 2), (1, 3), (2, 2), (3, 3)], None);
    let right = Net(vec![0], vec![(0, 2), (0, 3), (2, 2), (3, 3)], None);
    let a = Graph::explore(&left, Mode::Terminal, Limits::default()).unwrap();
    let b = Graph::explore(&right, Mode::Terminal, Limits::default()).unwrap();
    let emit = |s: &u8, _: Option<&u8>, t: &u8| if *s == 0 { 0 } else { *t };
    let x = a.language(emit, &[]).unwrap();
    let y = b.language(emit, &[]).unwrap();
    assert!(matches!(
        x.included_in(&y, 128, 128),
        Inclusion::Included { .. }
    ));
    assert!(matches!(
        y.included_in(&x, 128, 128),
        Inclusion::Included { .. }
    ));
    assert_eq!(
        x.included_in(&y, 1, 128),
        Inclusion::Inconclusive(Reason::Product)
    );
}
#[test]
fn distinction_and_fairness() {
    let m = Net(vec![0], vec![(0, 2), (2, 0), (0, 1), (1, 1)], None);
    let g = Graph::explore(&m, Mode::Terminal, Limits::default()).unwrap();
    let emit = |_: &u8, _: Option<&u8>, s: &u8| *s;
    let f = |_: &u8, a: &u8, _: &u8| *a == 1;
    let x = g.language(emit, &[Fairness::weak("exit", f)]).unwrap();
    let y = g.language(emit, &[Fairness::strong("exit", f)]).unwrap();
    let Inclusion::Violated { prefix, period } = x.included_in(&y, 200, 200) else {
        panic!()
    };
    assert!(!period.is_empty() && !period.contains(&1) && !prefix.contains(&1));
    assert!(matches!(
        y.included_in(&x, 200, 200),
        Inclusion::Included { .. }
    ));
    let none = g
        .language(
            emit,
            &[Fairness::weak("false", |_, _, _| false).enabled(|_| true)],
        )
        .unwrap();
    assert_eq!(
        none.included_in(&x, 200, 200),
        Inclusion::Inconclusive(Reason::NoFairBehavior)
    );
    assert!(matches!(
        x.included_in(&none, 200, 200),
        Inclusion::Violated { .. }
    ));
}

#[test]
fn exhaustive_visible_two_state_graphs() {
    // Observing the source exposes every vertex of an infinite path. Since
    // every prefix extends, inclusion reduces to reachable edge containment.
    fn system(mask: u8) -> (Net, [u8; 2]) {
        let mut rows = [mask & 3, mask >> 2];
        let mut edges = vec![];
        for s in 0..2u8 {
            for t in 0..2u8 {
                if rows[s as usize] & (1 << t) != 0 {
                    edges.push((s, t));
                }
            }
            if rows[s as usize] == 0 {
                rows[s as usize] = 1 << s;
            }
        }
        (Net(vec![0], edges, None), rows)
    }
    for i in 0..16 {
        for j in 0..16 {
            let (m, a) = system(i);
            let (n, b) = system(j);
            let expected = a[0] & !b[0] == 0 && (a[0] & 2 == 0 || a[1] & !b[1] == 0);
            let g = Graph::explore(&m, Mode::Terminal, Limits::default()).unwrap();
            let h = Graph::explore(&n, Mode::Terminal, Limits::default()).unwrap();
            let emit = |s: &u8, _: Option<&u8>, _: &u8| *s;
            let left = g.language(emit, &[]).unwrap();
            let right = h.language(emit, &[]).unwrap();
            match left.included_in(&right, 256, 16) {
                Inclusion::Included { .. } => assert!(expected),
                Inclusion::Inconclusive(e) => panic!("{e:?}"),
                Inclusion::Violated { prefix, period } => {
                    assert!(!expected && !period.is_empty());
                    let letters = [prefix, period.clone(), period].concat();
                    assert_eq!(letters[0], 0);
                    let legal = |r: [u8; 2]| {
                        letters
                            .windows(2)
                            .all(|w| r[w[0] as usize] & (1 << w[1]) != 0)
                    };
                    assert!(legal(a) && !legal(b));
                }
            }
        }
    }
}
