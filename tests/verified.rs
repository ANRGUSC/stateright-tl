//! The verified kernel against known answers and against the unverified search.
#![cfg(feature = "temporal")]
use rand::{RngExt, SeedableRng, rngs::StdRng};
use stateright::{Model, temporal::*};

/// Labelled edges (source, action, target). Duplicates and self-loops are kept.
#[derive(Clone)]
struct Labelled(Vec<u8>, Vec<(u8, char, u8)>);
impl Model for Labelled {
    type State = u8;
    type Action = (char, u8);
    fn init_states(&self) -> Vec<u8> {
        self.0.clone()
    }
    fn actions(&self, s: &u8, out: &mut Vec<Self::Action>) {
        out.extend(self.1.iter().filter(|e| e.0 == *s).map(|e| (e.1, e.2)))
    }
    fn next_state(&self, _: &u8, a: Self::Action) -> Option<u8> {
        Some(a.1)
    }
}
type F = Fairness<u8, (char, u8)>;
type P = Formula<u8, (char, u8)>;
fn act(strong: bool, name: char) -> F {
    let taken = move |_: &u8, a: &(char, u8), _: &u8| a.0 == name;
    if strong {
        Fairness::strong(name, taken)
    } else {
        Fairness::weak(name, taken)
    }
}
fn at(s: u8) -> P {
    Formula::state("at", move |x| *x == s)
}

const A: u8 = 0;
const B: u8 = 1;
const GOAL: u8 = 2;
/// A and B alternate forever unless the action `win`, enabled only at A, is taken.
fn race() -> Labelled {
    Labelled(vec![A], vec![(A, 's', B), (B, 's', A), (A, 'w', GOAL)])
}

/// The case that separates the two notions of fairness: `win` is enabled again
/// and again but never continuously.
#[test]
fn weak_and_strong_fairness_differ() {
    for mode in [Mode::Terminal, Mode::Tlc] {
        let m = race();
        let g = Graph::explore(&m, mode, Limits::default()).unwrap();
        let p = at(GOAL).eventually();
        // Progress of the alternation itself, so that no run just stutters.
        for (strong, holds) in [(false, false), (true, true)] {
            let fs = [act(false, 's'), act(strong, 'w')];
            let verdict = g.check(&p, &fs);
            assert_eq!(verdict == Verdict::Verified, holds, "{mode:?} {verdict:?}");
            if let Verdict::Violated(t) = &verdict {
                assert!(g.replay(t) && g.fair(t, &fs) && g.holds(t, &p) == Some(false));
                // The loop must go through B, or `win` would be continuously enabled.
                assert!(t.cycle.iter().any(|&(s, _)| g.states()[s] == B));
                assert!(!g.fair(t, &[act(true, 'w')]));
            }
            assert_eq!(g.check_parallel(&p, &fs, 3) == Verdict::Verified, holds);
            let assuming = g.assuming(&fs);
            assert_eq!(assuming.check(&p) == Verdict::Verified, holds);
            assert_eq!(assuming.check_parallel(&p, 3) == Verdict::Verified, holds);
        }
        assert!(matches!(g.check(&p, &[]), Verdict::Violated(_)));
    }
}

#[test]
fn fairness_controls() {
    let m = race();
    let g = Graph::explore(&m, Mode::Tlc, Limits::default()).unwrap();
    let p = at(GOAL).eventually();
    for strong in [false, true] {
        // An action that no state enables asks for nothing.
        let fs = [act(false, 's'), act(strong, 'x')];
        assert!(matches!(g.check(&p, &fs), Verdict::Violated(_)));
        // Enabled everywhere by declaration, `win` must be taken, but it cannot
        // be taken again after the goal. No run is fair.
        let fs = [act(strong, 'w').enabled(|_| true)];
        assert_eq!(
            g.check(&p, &fs),
            Verdict::Inconclusive(Reason::NoFairBehavior)
        );
        // Declared enabled before the goal, it is continuously enabled there.
        let fs = [act(strong, 'w').enabled(|s| *s != GOAL)];
        assert_eq!(g.check(&p, &fs), Verdict::Verified);
        // Declared disabled everywhere, it asks for nothing.
        let fs = [act(false, 's'), act(strong, 'w').enabled(|_| false)];
        assert!(matches!(g.check(&p, &fs), Verdict::Violated(_)));
        // Never enabled together with an impossible class is still infeasible.
        let fs = [act(strong, 'x'), act(!strong, 'y').enabled(|_| true)];
        assert_eq!(
            g.check(&p, &fs),
            Verdict::Inconclusive(Reason::NoFairBehavior)
        );
    }
}

/// Two proposers can defer to each other forever, or one is elected.
#[test]
fn leader_election_needs_the_right_fairness() {
    // 0 idle, 1 and 2 campaigning, 3 elected. Campaigns can be withdrawn.
    let edges = vec![
        (0, 'c', 1),
        (0, 'c', 2),
        (1, 'd', 0),
        (2, 'd', 0),
        (1, 'e', 3),
        (2, 'e', 3),
    ];
    let m = Labelled(vec![0], edges);
    let g = Graph::explore(&m, Mode::Tlc, Limits::default()).unwrap();
    let elected = at(3).eventually();
    let stable = at(3).always().eventually();
    let with = |strong| [act(false, 'c'), act(strong, 'e')];
    assert_eq!(g.check(&elected, &with(true)), Verdict::Verified);
    assert_eq!(g.check(&stable, &with(true)), Verdict::Verified);
    assert!(matches!(
        g.check(&elected, &with(false)),
        Verdict::Violated(_)
    ));
}

/// Parallel edges with different labels are different steps.
#[test]
fn parallel_edges_and_self_loops_are_distinct() {
    let m = Labelled(vec![0], vec![(0, 'a', 0), (0, 'b', 0), (0, 'b', 0)]);
    let g = Graph::explore(&m, Mode::Terminal, Limits::default()).unwrap();
    assert_eq!(g.edges(0).len(), 3);
    let took = |c| {
        Formula::step("took", move |_, a: Option<&(char, u8)>, _| {
            a.unwrap().0 == c
        })
    };
    let often = |c| took(c).eventually().always();
    let Verdict::Violated(t) = g.check(&often('a'), &[act(true, 'b')]) else {
        panic!()
    };
    assert!(t.cycle.iter().all(|h| h.1 != 0));
    assert_eq!(g.check(&often('a'), &[act(false, 'a')]), Verdict::Verified);
}

/// Limits on the product must not cut the search for a fair run, which has none.
#[test]
fn product_limits_do_not_apply_to_feasibility() {
    let m = race();
    let limits = Limits {
        product_nodes: Some(1),
        product_edges: Some(1),
        ..Limits::default()
    };
    let g = Graph::explore(&m, Mode::Tlc, limits).unwrap();
    let fs = [act(false, 's')];
    let p = P::constant(true);
    assert_eq!(g.check(&p, &fs), Verdict::Verified);
    assert_eq!(g.assuming(&fs).check(&p), Verdict::Verified);
    assert!(matches!(
        g.fair_eventually(|s| *s == GOAL, &fs),
        Verdict::Violated(_)
    ));
    let p = at(GOAL).eventually();
    assert_eq!(g.check(&p, &fs), Verdict::Inconclusive(Reason::Product));
}

/// A window of 12 steps gives thousands of obligation sets on three states.
#[test]
fn many_obligation_sets() {
    let m = race();
    let g = Graph::explore(&m, Mode::Tlc, Limits::default()).unwrap();
    let mut x = at(GOAL);
    for _ in 0..12 {
        x = x.next();
    }
    // The goal is never left.
    assert_eq!(
        g.check(&at(GOAL).implies(x.clone()).always(), &[]),
        Verdict::Verified
    );
    let p = !at(B).implies(!x).always();
    let Verdict::Violated(t) = g.check(&p, &[]) else {
        panic!()
    };
    assert!(g.fair(&t, &[]) && g.holds(&t, &p) == Some(false));
}

fn formula(r: &mut StdRng, d: u8) -> P {
    if d == 0 {
        let mask = r.random::<u8>();
        return if r.random() {
            Formula::state("state", move |s: &u8| mask & (1 << s) != 0)
        } else {
            Formula::step("step", move |_, a: Option<&(char, u8)>, t| {
                a.is_some_and(|a| a.0 == 'a') ^ (mask & (1u8 << *t) != 0)
            })
        };
    }
    let x = formula(r, d - 1);
    match r.random_range(0..10) {
        0 => !x,
        1 => x.next(),
        2 => x.always(),
        3 => x.eventually(),
        4 => x.until(formula(r, d - 1)),
        5 => x.release(formula(r, d - 1)),
        6 => x.weak_until(formula(r, d - 1)),
        7 => x.leads_to(formula(r, d - 1)),
        8 => x.or(formula(r, d - 1)),
        _ => x.and(formula(r, d - 1)),
    }
}

/// Random graphs, formulas and mixed fairness, judged by both searches. The
/// second one shares neither the tableau nor the acceptance search.
#[test]
fn agrees_with_the_unverified_search() {
    let mut r = StdRng::seed_from_u64(20261224);
    let cases = std::env::var("KERNEL_CASES").map_or(4000, |n| n.parse().unwrap());
    let mut seen = [0; 3];
    for case in 0..cases {
        let n = r.random_range(1..=6u8);
        let edges = (0..r.random_range(0..=3 * n))
            .map(|_| {
                let label = ['a', 'b', 'c'][r.random_range(0..3)];
                (r.random_range(0..n), label, r.random_range(0..n))
            })
            .collect();
        let roots = (0..r.random_range(1..=2)).map(|_| r.random_range(0..n));
        let m = Labelled(roots.collect(), edges);
        let mode = [Mode::Terminal, Mode::Tlc][r.random_range(0..2)];
        let g = Graph::explore(&m, mode, Limits::default()).unwrap();
        let fs: Vec<_> = (0..r.random_range(0..=3))
            .map(|_| {
                let f = act(r.random(), ['a', 'b', 'c'][r.random_range(0..3)]);
                if r.random_range(0..4) == 0 {
                    let mask = r.random::<u8>();
                    f.enabled(move |s| mask & (1 << s) != 0)
                } else {
                    f
                }
            })
            .collect();
        let depth = r.random_range(1..=3);
        let p = formula(&mut r, depth);
        let ours = g.check(&p, &fs);
        let theirs = match g.product_evidence(&p, &fs) {
            Ok((verdict, _)) => verdict,
            Err(reason) => Verdict::Inconclusive(reason),
        };
        match (&ours, &theirs) {
            (Verdict::Verified, Verdict::Verified) => seen[0] += 1,
            (Verdict::Violated(t), Verdict::Violated(_)) => {
                assert!(g.replay(t) && g.fair(t, &fs) && g.holds(t, &p) == Some(false));
                seen[1] += 1;
            }
            (Verdict::Inconclusive(a), Verdict::Inconclusive(b)) => {
                assert_eq!((a, b), (&Reason::NoFairBehavior, &Reason::NoFairBehavior));
                seen[2] += 1;
            }
            _ => panic!("case {case}: {ours:?} against {theirs:?}"),
        }
    }
    eprintln!("verified, violated, infeasible: {seen:?} of {cases}");
    assert!(seen.iter().all(|&k| k > cases / 100));
}
