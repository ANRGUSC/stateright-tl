//! What a partly explored graph may and may not say.
#![cfg(feature = "temporal")]
use rand::{RngExt, SeedableRng, rngs::StdRng};
use stateright::{Model, temporal::*};
use std::time::{Duration, Instant};

/// Labelled edges (source, action, target), with a boundary.
#[derive(Clone)]
struct Labelled {
    init: Vec<u8>,
    edges: Vec<(u8, char, u8)>,
    below: u8,
}
impl Model for Labelled {
    type State = u8;
    type Action = (char, u8);
    fn init_states(&self) -> Vec<u8> {
        self.init.clone()
    }
    fn actions(&self, s: &u8, out: &mut Vec<Self::Action>) {
        out.extend(self.edges.iter().filter(|e| e.0 == *s).map(|e| (e.1, e.2)))
    }
    fn next_state(&self, _: &u8, a: Self::Action) -> Option<u8> {
        Some(a.1)
    }
    fn within_boundary(&self, s: &u8) -> bool {
        *s < self.below
    }
}
type F = Fairness<u8, (char, u8)>;
type P = Formula<u8, (char, u8)>;
fn model(init: &[u8], edges: &[(u8, char, u8)]) -> Labelled {
    Labelled {
        init: init.to_vec(),
        edges: edges.to_vec(),
        below: u8::MAX,
    }
}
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
fn states(n: usize) -> Limits {
    Limits {
        states: Some(n),
        ..Limits::default()
    }
}
fn cut(r: Reason) -> Verdict {
    Verdict::Inconclusive(r)
}

#[test]
fn finds_a_bug_before_the_limit() {
    let m = model(&[0], &[(0, 'a', 1), (1, 'a', 2), (2, 'a', 3), (1, 'b', 9)]);
    assert!(Graph::explore(&m, Mode::Terminal, states(3)).is_err());
    let p = Partial::explore(&m, Mode::Terminal, states(3)).unwrap();
    assert_eq!(
        (p.states(), p.missing()),
        (&[0, 1, 2][..], Some(&Reason::States))
    );
    assert_eq!((p.open(0), p.open(1), p.open(2)), (false, true, true));
    let Verdict::Violated(t) = p.invariant(|s| *s != 2) else {
        panic!()
    };
    assert_eq!(t.prefix, [(0, 0), (1, 0)]);
    assert!(p.replay(&t) && p.display(&t).is_some());
    assert!(matches!(p.reach(|s| *s == 1), Verdict::Witness(_)));
    assert_eq!(p.invariant(|s| *s != 3), cut(Reason::States));
    assert_eq!(p.reach(|s| *s == 3), cut(Reason::States));
    assert_eq!(p.step_invariant(|_, a, _| a.0 != 'b'), cut(Reason::States));
    // States 1 and 2 have no steps, or not all, only because of the limit.
    assert_eq!(p.deadlocks(|_| false), cut(Reason::States));
}

/// A state whose steps are missing does not look like one that stays put.
#[test]
fn an_open_state_is_no_deadlock_and_no_loop() {
    let m = model(&[0], &[(0, 'a', 1), (1, 'a', 2)]);
    for mode in [Mode::Terminal, Mode::Tlc] {
        let p = Partial::explore(&m, mode, states(2)).unwrap();
        assert!(p.open(1) && p.edges(1).is_empty());
        assert_eq!(p.deadlocks(|_| false), cut(Reason::States));
        let only_bad_at_the_edge = at(1).eventually().implies(at(2).eventually());
        assert_eq!(p.check(&only_bad_at_the_edge, &[]), cut(Reason::States));
    }
}

/// The step that would make the class enabled is beyond the limit.
#[test]
fn fairness_is_not_read_off_missing_steps() {
    // Weakly fair 'w' leaves the loop, so the goal is reached.
    let m = model(&[0], &[(0, 's', 1), (1, 's', 0), (0, 'w', 7), (1, 'w', 7)]);
    let goal = at(7).eventually();
    let whole = Graph::explore(&m, Mode::Terminal, Limits::default()).unwrap();
    assert_eq!(whole.check(&goal, &[act(false, 'w')]), Verdict::Verified);
    let p = Partial::explore(&m, Mode::Terminal, states(2)).unwrap();
    assert_eq!(p.states(), [0, 1]);
    // In the part, no 'w' is to be seen, and the loop would look fair.
    assert_eq!(p.check(&goal, &[act(false, 'w')]), cut(Reason::States));
    // Without assumptions the loop is a genuine violation.
    let Verdict::Violated(t) = p.check(&goal, &[]) else {
        panic!()
    };
    assert!(p.replay(&t) && !p.fair(&t, &[act(false, 'w')]) && p.fair(&t, &[]));
    // Declared enabledness needs no steps.
    let declared = |on: bool| [act(false, 'w').enabled(move |_| on)];
    assert_eq!(p.check(&goal, &declared(true)), cut(Reason::States));
    assert!(matches!(
        p.check(&goal, &declared(false)),
        Verdict::Violated(_)
    ));
}

/// The way to a loop may lead through open states.
#[test]
fn open_states_may_lead_to_a_loop() {
    let m = model(&[0], &[(0, 'a', 1), (0, 'b', 9), (1, 'l', 1)]);
    let p = Partial::explore(&m, Mode::Terminal, states(2)).unwrap();
    assert!(p.open(0) && !p.open(1));
    let Verdict::Violated(t) = p.check(&at(9).eventually(), &[act(true, 'b')]) else {
        panic!()
    };
    assert_eq!((t.prefix, t.cycle), (vec![(0, 0)], vec![(1, 0)]));
}

#[test]
fn every_kind_of_cut() {
    let chain: Vec<_> = (0..50).map(|i| (i, 'a', i + 1)).collect();
    let mut m = model(&[0], &chain);
    let whole = Limits::default;
    let bytes = 700;
    for (limits, reason) in [
        (states(9), Reason::States),
        (
            Limits {
                depth: Some(9),
                ..whole()
            },
            Reason::Depth,
        ),
        (
            Limits {
                edges: Some(9),
                ..whole()
            },
            Reason::Edges,
        ),
        (
            Limits {
                bytes: Some(bytes),
                ..whole()
            },
            Reason::Memory,
        ),
    ] {
        let p = Partial::explore(&m, Mode::Terminal, limits).unwrap();
        assert_eq!(p.missing(), Some(&reason));
        assert_eq!(p.invariant(|s| *s < 60), cut(reason.clone()));
        assert!(matches!(p.invariant(|s| *s != 3), Verdict::Violated(_)));
        assert!(p.complete().is_err());
    }
    m.below = 20;
    let p = Partial::explore(&m, Mode::Terminal, whole()).unwrap();
    assert_eq!(
        (p.stats().states, p.missing()),
        (20, Some(&Reason::Boundary))
    );
    m.init = vec![30, 0];
    let p = Partial::explore(&m, Mode::Terminal, whole()).unwrap();
    assert_eq!((p.states()[0], p.initial()), (0, &[0][..]));
    m.init = vec![30];
    let none = Partial::explore(&m, Mode::Terminal, whole());
    assert_eq!(none.err(), Some(Reason::Boundary));
    m.init = vec![];
    let none = Partial::explore(&m, Mode::Terminal, whole());
    assert!(matches!(none.err(), Some(Reason::Invalid(_))));
}

/// Never ends by itself.
struct Endless;
impl Model for Endless {
    type State = u64;
    type Action = ();
    fn init_states(&self) -> Vec<u64> {
        vec![0]
    }
    fn actions(&self, _: &u64, out: &mut Vec<()>) {
        out.push(())
    }
    fn next_state(&self, s: &u64, _: ()) -> Option<u64> {
        Some(s + 1)
    }
}
#[test]
fn a_deadline_keeps_what_was_found() {
    let soon = Limits {
        deadline: Some(Instant::now() + Duration::from_millis(50)),
        ..Limits::default()
    };
    let p = Partial::explore(&Endless, Mode::Terminal, soon).unwrap();
    assert_eq!(p.missing(), Some(&Reason::Timeout));
    // The deadline has passed for checks as well.
    assert_eq!(p.invariant(|s| *s < 10), cut(Reason::Timeout));
    let p = p.with_limits(Limits::default());
    assert!(matches!(p.invariant(|s| *s < 10), Verdict::Violated(_)));
    assert_eq!(p.invariant(|_| true), cut(Reason::Timeout));
}

#[test]
fn a_complete_part_is_a_graph() {
    let m = model(&[0], &[(0, 'a', 1), (1, 'a', 0)]);
    let p = Partial::explore(&m, Mode::Tlc, Limits::default()).unwrap();
    // Even now it does not verify.
    assert!(matches!(
        p.invariant(|_| true),
        Verdict::Inconclusive(Reason::Unsupported(_))
    ));
    let Ok(g) = p.complete() else { panic!() };
    let same = Graph::explore(&m, Mode::Tlc, Limits::default()).unwrap();
    assert_eq!((g.states(), g.stats()), (same.states(), same.stats()));
    assert_eq!(g.invariant(|_| true), Verdict::Verified);
}

fn random_formula(r: &mut StdRng, depth: usize) -> P {
    if depth == 0 || r.random_bool(0.2) {
        let n = r.random_range(0..8u8);
        return if r.random_bool(0.5) {
            Formula::state("s", move |s| s % 4 == n % 4)
        } else {
            Formula::step("a", move |_, a: Option<&(char, u8)>, _| {
                a.is_some_and(|a| a.0 as u8 % 3 == n % 3)
            })
        };
    }
    let mut sub = || random_formula(r, depth - 1);
    let (a, b) = (sub(), sub());
    match r.random_range(0..6) {
        0 => !a,
        1 => a.and(b),
        2 => a.next(),
        3 => a.until(b),
        4 => a.release(b),
        _ => a.or(b),
    }
}

/// Whatever the part reports is true of the whole graph, for every kind of cut.
#[test]
fn findings_carry_over_to_the_whole_model() {
    let cases = std::env::var("PARTIAL_CASES").map_or(20_000, |n| n.parse().unwrap());
    let mut r = StdRng::seed_from_u64(4);
    let (mut found, mut missed) = ([0; 4], 0);
    for case in 0..cases {
        let n = r.random_range(1..8u8);
        let edges: Vec<_> = (0..r.random_range(0..16))
            .map(|_| {
                let name = b'a' + r.random_range(0..3u8);
                (r.random_range(0..n), name as char, r.random_range(0..n))
            })
            .collect();
        let init: Vec<_> = (0..r.random_range(1..3))
            .map(|_| r.random_range(0..n))
            .collect();
        let mode = [Mode::Terminal, Mode::Tlc][r.random_range(0..2)];
        let m = model(&init, &edges);
        let mut inner = m.clone();
        let whole = Graph::explore(&m, mode, Limits::default()).unwrap();
        let k = r.random_range(1..8);
        let limits = match r.random_range(0..4) {
            0 => states(k),
            1 => Limits {
                depth: Some(k / 2),
                ..Limits::default()
            },
            2 => Limits {
                edges: Some(k),
                ..Limits::default()
            },
            _ => {
                inner.below = k as u8;
                Limits::default()
            }
        };
        let Ok(part) = Partial::explore(&inner, mode, limits) else {
            continue;
        };
        // The rows of closed states are those of the whole graph.
        for (i, s) in part.states().iter().enumerate() {
            let j = whole.states().iter().position(|x| x == s).unwrap();
            let row = |e: &Edge<(char, u8)>| (e.index, e.action);
            let known: Vec<_> = part.edges(i).iter().map(row).collect();
            let all: Vec<_> = whole.edges(j).iter().map(row).collect();
            assert!(known.iter().all(|e| all.contains(e)));
            assert_eq!(part.open(i), known != all, "case {case}");
        }
        assert_eq!(
            part.missing().is_none(),
            {
                part.states().len() == whole.states().len()
                    && (0..part.states().len()).all(|i| !part.open(i))
            } && part.initial().len() == whole.initial().len()
        );

        let p = random_formula(&mut r, 3);
        let fs: Vec<F> = (0..r.random_range(0..3))
            .map(|_| {
                let f = act(r.random(), (b'a' + r.random_range(0..3u8)) as char);
                let on = r.random_range(0..4u8);
                if r.random_bool(0.3) {
                    f.enabled(move |s| s % 4 == on)
                } else {
                    f
                }
            })
            .collect();
        let bad = r.random_range(0..8u8);
        let gone = r.random_range(0..3u8);
        let answers = [
            (part.check(&p, &fs), whole.check(&p, &fs)),
            (
                part.invariant(|s| *s != bad),
                whole.invariant(|s| *s != bad),
            ),
            (
                part.step_invariant(|_, a, _| a.0 as u8 != b'a' + gone),
                whole.step_invariant(|_, a, _| a.0 as u8 != b'a' + gone),
            ),
            (part.deadlocks(|_| false), whole.deadlocks(|_| false)),
        ];
        for (kind, (partial, truth)) in answers.into_iter().enumerate() {
            match partial {
                Verdict::Violated(t) => {
                    assert!(
                        matches!(truth, Verdict::Violated(_)),
                        "case {case}: {truth:?}"
                    );
                    assert!(part.replay(&t));
                    // The same steps in the whole graph.
                    let id = |i: usize| whole.states().iter().position(|x| *x == part.states()[i]);
                    let hop = |&(i, k): &Hop| {
                        let (j, index) = (id(i).unwrap(), part.edges(i)[k].index);
                        (
                            j,
                            whole
                                .edges(j)
                                .iter()
                                .position(|e| e.index == index)
                                .unwrap(),
                        )
                    };
                    let t = Trace {
                        start: id(t.start).unwrap(),
                        prefix: t.prefix.iter().map(hop).collect(),
                        cycle: t.cycle.iter().map(hop).collect(),
                    };
                    assert!(whole.replay(&t), "case {case}");
                    if kind == 0 {
                        assert!(whole.fair(&t, &fs), "case {case}");
                        assert_eq!(whole.holds(&t, &p), Some(false), "case {case}");
                    }
                    found[kind] += 1;
                }
                Verdict::Inconclusive(_) => {
                    if matches!(truth, Verdict::Violated(_)) {
                        // With everything explored nothing is missed.
                        assert!(part.missing().is_some(), "case {case}");
                        missed += 1;
                    }
                }
                v => panic!("case {case}: {v:?}"),
            }
        }
    }
    println!("found {found:?}, missed {missed}");
    assert!(found.iter().all(|&n| n > cases / 100) && missed > cases / 100);
}
