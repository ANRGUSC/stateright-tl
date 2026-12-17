//! Property-based comparison of arbitrary operator nesting with fixed point semantics.
#![cfg(feature = "temporal")]
mod common;
use common::Net;
use rand::{RngExt, SeedableRng, rngs::StdRng};
use stateright::temporal::*;
fn formula(r: &mut StdRng, d: u8) -> Formula<u8, u8> {
    if d == 0 {
        let mask = r.random::<u8>();
        return if r.random() {
            Formula::state("state", move |s: &u8| mask & (1 << s) != 0)
        } else {
            Formula::step("edge", move |_, a: Option<&u8>, _| {
                a.is_some_and(|k| mask & (1 << k) != 0)
            })
        };
    }
    let x = formula(r, d - 1);
    match r.random_range(0..11) {
        0 => !x,
        1 => x.next(),
        2 => x.always(),
        3 => x.eventually(),
        4 => x.until(formula(r, d - 1)),
        5 => x.release(formula(r, d - 1)),
        6 => x.weak_until(formula(r, d - 1)),
        7 => x.leads_to(formula(r, d - 1)),
        8 => x.implies(formula(r, d - 1)),
        9 => x.or(formula(r, d - 1)),
        _ => x.and(formula(r, d - 1)),
    }
}
#[test]
fn seeded_words() {
    let mut rng = StdRng::seed_from_u64(4917);
    for case in 0..2000 {
        let n = rng.random_range(1..=8);
        let start = rng.random_range(0..n);
        let mut edges: Vec<_> = (1..n).map(|i| (i - 1, i)).collect();
        edges.push((n - 1, start));
        let m = Net(vec![0], edges, None);
        let g = Graph::explore(&m, Mode::Terminal, Limits::default()).unwrap();
        let path = Trace {
            start: 0,
            prefix: (0..start as usize).map(|i| (i, 0)).collect(),
            cycle: (start as usize..n as usize).map(|i| (i, 0)).collect(),
        };
        assert!(g.replay(&path));
        let p = formula(&mut rng, 3);
        let truth = g.holds(&path, &p).unwrap();
        match g.check(&p, &[]) {
            Verdict::Verified => assert!(truth, "case {case}"),
            Verdict::Violated(t) => assert!(!truth && g.replay(&t), "case {case}"),
            v => panic!("case {case} {v:?}"),
        }
    }
}
