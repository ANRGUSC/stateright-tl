//! The Lasso backend with its real worker, through the public API.
//!
//! These tests are ignored by default because the worker takes a Lean toolchain to build. They never pass
//! without it: every one fails if the worker is missing. After `integration/lasso-worker/setup.sh`, run
//! `cargo test --features temporal-lasso -- --include-ignored`.
#![cfg(feature = "temporal-lasso")]
use rand::{RngExt, SeedableRng, rngs::StdRng};
use stateright::{Model, temporal::*};
use std::{
    cell::Cell,
    rc::Rc,
    sync::{Arc, atomic::AtomicBool},
    time::{Duration, Instant},
};

/// Labelled steps (from, label, to), in this order. Parallel steps and self-loops are kept.
#[derive(Clone, Debug)]
struct Net {
    init: Vec<u8>,
    steps: Vec<(u8, u8, u8)>,
}
fn net(init: &[u8], steps: &[(u8, u8, u8)]) -> Net {
    Net {
        init: init.into(),
        steps: steps.into(),
    }
}
impl Model for Net {
    type State = u8;
    type Action = (u8, u8);
    fn init_states(&self) -> Vec<u8> {
        self.init.clone()
    }
    fn actions(&self, s: &u8, out: &mut Vec<(u8, u8)>) {
        out.extend(self.steps.iter().filter(|e| e.0 == *s).map(|e| (e.1, e.2)));
    }
    fn next_state(&self, _: &u8, a: (u8, u8)) -> Option<u8> {
        Some(a.1)
    }
}
type F = Formula<u8, (u8, u8)>;
type Class = Fairness<u8, (u8, u8)>;
fn at(s: u8) -> F {
    Formula::state(format!("at {s}"), move |x| *x == s)
}
fn by(label: u8) -> F {
    Formula::step(format!("by {label}"), move |_, a: Option<&(u8, u8)>, _| {
        a.is_some_and(|a| a.0 == label)
    })
}
fn stutter() -> F {
    Formula::step("stutter", |_, a: Option<&(u8, u8)>, _| a.is_none())
}
fn weak(label: u8) -> Class {
    Fairness::weak(format!("wf {label}"), move |_, a: &(u8, u8), _| {
        a.0 == label
    })
}
fn strong(label: u8) -> Class {
    Fairness::strong(format!("sf {label}"), move |_, a: &(u8, u8), _| {
        a.0 == label
    })
}
fn explore(m: &Net, mode: Mode) -> Graph<'_, Net> {
    Graph::explore(m, mode, Limits::default()).unwrap()
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum Expect {
    Holds,
    Fails,
    Vacuous,
}
use Expect::*;
fn outcome(v: &Verdict) -> Expect {
    match v {
        Verdict::Verified => Holds,
        Verdict::Violated(_) => Fails,
        Verdict::Inconclusive(Reason::NoFairBehavior) => Vacuous,
        other => panic!("{other:?}"),
    }
}
/// Each engine alone and both together give the known answer, with a trace that passes every check.
fn expect(g: &Graph<Net>, p: &F, fs: &[Class], answer: Expect) -> BackendReport {
    let mut session = g
        .assuming(fs)
        .with_backend(Backend::Both, LassoOptions::default())
        .replaying();
    let both = session.check(p);
    assert_eq!(both.consensus, Some(Consensus::Agree), "{both}");
    for backend in [Backend::Rust, Backend::Lasso, Backend::Both] {
        let r = session.check_with(p, backend);
        assert_eq!(outcome(&r.verdict), answer, "{backend}: {r}");
        if let Some(t) = r.trace() {
            assert!(g.replay(t) && g.fair(t, fs) && g.holds(t, p) == Some(false));
            assert!(r.rust.iter().chain(&r.lasso).all(|e| e.replayed));
        }
    }
    // A session of its own, in the other order, so nothing depends on what was cached above.
    let alone = g.check_with_backend(p, fs, Backend::Lasso);
    assert_eq!(outcome(&alone.verdict), answer, "{alone}");
    both
}

/// 0 and 1 alternate. Label 9 leads from 0 to the goal 2, which is absorbing.
fn alternating() -> Net {
    net(&[0], &[(0, 0, 1), (0, 9, 2), (1, 0, 0), (2, 1, 2)])
}

#[test]
#[ignore = "needs the Lasso worker"]
fn strong_fairness_is_stronger_than_weak() {
    let m = alternating();
    for mode in [Mode::Tlc, Mode::Terminal] {
        let g = explore(&m, mode);
        let goal = at(2).eventually();
        let run = |fs: Vec<Class>, answer| expect(&g, &goal, &fs, answer);
        run(vec![], Fails);
        // The clock rules out stuttering forever, so only the alternation remains.
        run(vec![weak(0), weak(9)], Fails);
        run(vec![weak(0), strong(9)], Holds);
        run(vec![strong(0), weak(9)], Fails);
        // Without the clock a stutter at 1 disables label 9 for good.
        run(
            vec![strong(9)],
            if mode == Mode::Tlc { Fails } else { Holds },
        );
        // Never enabled, so it assumes nothing.
        run(vec![weak(0), strong(9), weak(77), strong(78)], Holds);
        run(vec![weak(77), strong(78)], Fails);
        // Taken forever at the goal.
        expect(
            &g,
            &by(1).eventually().always(),
            &[weak(0), strong(9), weak(1)],
            Holds,
        );
    }
}

#[test]
#[ignore = "needs the Lasso worker"]
fn weak_fairness_of_a_continuously_enabled_action() {
    let m = net(&[0], &[(0, 0, 0), (0, 1, 1)]);
    let g = explore(&m, Mode::Tlc);
    expect(&g, &at(1).eventually(), &[], Fails);
    expect(&g, &at(1).eventually(), &[weak(0)], Fails);
    expect(&g, &at(1).eventually(), &[weak(1)], Holds);
    expect(&g, &at(1).eventually(), &[strong(1)], Holds);
}

#[test]
#[ignore = "needs the Lasso worker"]
fn infeasible_assumptions_verify_nothing() {
    let m = alternating();
    let g = explore(&m, Mode::Tlc);
    let never = || Fairness::weak("never", |_: &u8, _: &(u8, u8), _: &u8| false).enabled(|_| true);
    for p in [at(2).eventually(), F::constant(true), F::constant(false)] {
        let r = expect(&g, &p, &[never()], Vacuous);
        assert_eq!(r.lasso.unwrap().fair_run, None);
        expect(&g, &p, &[weak(0), never(), strong(9)], Vacuous);
    }
    // Satisfiable one by one but not together: label 0 forever and label 1 forever.
    let both = [
        Fairness::strong("zero", |_, a: &(u8, u8), _| a.0 == 0).enabled(|_| true),
        Fairness::strong("one", |_, a: &(u8, u8), _| a.0 == 1).enabled(|_| true),
    ];
    expect(&g, &F::constant(true), &both, Vacuous);
    expect(&g, &F::constant(true), &both[..1], Holds);
    expect(&g, &F::constant(true), &both[1..], Holds);
}

#[test]
#[ignore = "needs the Lasso worker"]
fn only_some_initial_states_have_fair_runs() {
    // State 1 cannot take label 5 although the class claims it is always enabled.
    let m = net(&[0, 1], &[(0, 5, 0), (1, 0, 1)]);
    let g = explore(&m, Mode::Terminal);
    let fs = [Fairness::weak("five", |_, a: &(u8, u8), _| a.0 == 5).enabled(|_| true)];
    let r = expect(&g, &at(0), &fs, Holds);
    let run = r.lasso.unwrap().fair_run.unwrap();
    assert!(run.start == 0 && g.fair(&run, &fs));
    expect(&g, &at(0), &[], Fails);
    expect(&g, &at(1), &fs, Fails);
}

#[test]
#[ignore = "needs the Lasso worker"]
fn parallel_steps_keep_their_identity() {
    // Three steps with the same endpoints, then one back. Labels 1 and 2 differ only in the action.
    let m = net(&[0], &[(0, 0, 1), (0, 1, 1), (0, 2, 1), (1, 3, 0)]);
    let g = explore(&m, Mode::Terminal);
    let gf = |f: F| f.eventually().always();
    // The only refutations take different parallel steps on different laps.
    for (labels, answer) in [
        (vec![1, 2], Fails),
        (vec![0, 1, 2, 3], Fails),
        (vec![1, 7], Holds),
    ] {
        let p = !F::all(labels.iter().map(|&k| gf(by(k))));
        let r = expect(&g, &p, &[], answer);
        if answer == Fails {
            let t = r.lasso.unwrap().verdict;
            let Verdict::Violated(t) = t else { panic!() };
            for k in labels {
                let taken = |&(s, i): &(usize, usize)| g.edges(s)[i].action.unwrap().0 == k;
                assert!(t.cycle.iter().any(taken), "label {k} is missing");
            }
        }
    }
    // No single step has two labels, and exactly one of them is always taken from state 0.
    expect(&g, &(!by(1).and(by(2))).always(), &[], Holds);
    let any = F::any((0..3).map(by));
    expect(&g, &at(0).implies(any).always(), &[], Holds);
    expect(&g, &gf(by(1)), &[strong(1)], Holds);
    expect(&g, &gf(by(1)), &[strong(2)], Fails);
    // The step into state 1 is the prefix of this refutation, so its slot is fixed too.
    let r = expect(&g, &!by(2), &[], Fails);
    let Verdict::Violated(t) = r.lasso.unwrap().verdict else {
        panic!()
    };
    assert_eq!(*t.prefix.first().or(t.cycle.first()).unwrap(), (0, 2));
    // Doubling a step changes nothing about `next`.
    expect(&g, &at(0).implies(at(1).next()).always(), &[], Holds);
    expect(&g, &at(0).implies(at(0).next().next()).always(), &[], Holds);
}

#[test]
#[ignore = "needs the Lasso worker"]
fn a_real_self_loop_is_not_a_stutter() {
    let m = net(&[0], &[(0, 4, 0)]);
    let g = explore(&m, Mode::Tlc);
    assert_eq!(g.edges(0).len(), 2);
    expect(&g, &stutter().eventually(), &[], Fails);
    expect(&g, &by(4).eventually(), &[], Fails);
    expect(&g, &by(4).eventually(), &[weak(4)], Holds);
    expect(&g, &stutter().or(by(4)).always(), &[], Holds);
    expect(
        &g,
        &stutter()
            .eventually()
            .always()
            .implies(by(4).always().eventually()),
        &[],
        Fails,
    );
    let g = explore(&m, Mode::Terminal);
    expect(&g, &by(4).always(), &[], Holds);
    // A stutter takes no action, so it never counts for a class whose predicate accepts everything.
    let m = net(&[0], &[(0, 0, 1)]);
    let g = explore(&m, Mode::Tlc);
    let all = [Fairness::weak("any", |_, _: &(u8, u8), _| true)];
    expect(&g, &at(1).eventually(), &all, Holds);
    expect(&g, &stutter().always().eventually(), &all, Holds);
}

#[test]
#[ignore = "needs the Lasso worker"]
fn step_predicates_see_both_ends() {
    let m = net(&[0], &[(0, 0, 1), (1, 0, 2), (2, 0, 2)]);
    let g = explore(&m, Mode::Tlc);
    let step = |from, to| {
        F::step(format!("{from}→{to}"), move |s: &u8, _, t: &u8| {
            (*s, *t) == (from, to)
        })
    };
    expect(&g, &step(1, 0).eventually(), &[], Fails);
    expect(&g, &step(0, 1).leads_to(step(1, 2)), &[weak(0)], Holds);
    expect(
        &g,
        &step(1, 2).implies(at(1).and(at(2).next())).always(),
        &[],
        Holds,
    );
    expect(&g, &step(0, 0).or(step(0, 1)), &[], Holds);
    expect(&g, &step(2, 2).always().eventually(), &[weak(0)], Holds);
}

#[test]
#[ignore = "needs the Lasso worker"]
fn next_and_positions() {
    let m = net(&[0], &[(0, 0, 1), (1, 1, 2), (2, 2, 1)]);
    let g = explore(&m, Mode::Terminal);
    let x = |f: F, n: usize| (0..n).fold(f, |f, _| f.next());
    for n in 0..12 {
        let s = if n == 0 { 0 } else { 2 - (n % 2) as u8 };
        expect(&g, &x(at(s), n), &[], Holds);
        expect(&g, &x(by(s), n), &[], Holds);
        expect(&g, &x(at((s + 1) % 3), n), &[], Fails);
    }
    // With stuttering the next position may repeat the state.
    let g = explore(&m, Mode::Tlc);
    expect(&g, &at(1).next(), &[], Fails);
    expect(&g, &at(1).next().or(at(0).next()), &[], Holds);
}

#[test]
#[ignore = "needs the Lasso worker"]
fn nested_until_and_release() {
    let m = net(
        &[0],
        &[(0, 0, 0), (0, 0, 1), (1, 0, 1), (1, 0, 2), (2, 0, 2)],
    );
    let g = explore(&m, Mode::Terminal);
    let (a, b, c) = (at(0), at(1), at(2));
    expect(&g, &a.clone().until(b.clone().until(c.clone())), &[], Fails);
    expect(
        &g,
        &a.clone().weak_until(b.clone().weak_until(c.clone())),
        &[],
        Holds,
    );
    expect(&g, &c.clone().release(!c.clone()), &[], Fails);
    expect(&g, &b.clone().release(a.clone().or(b.clone())), &[], Holds);
    expect(
        &g,
        &(!c.clone()).until(c.clone()).implies(b.eventually()),
        &[],
        Holds,
    );
    expect(&g, &c.clone().leads_to(c.clone().always()), &[], Holds);
    expect(&g, &a.leads_to(c), &[], Fails);
}

#[test]
#[ignore = "needs the Lasso worker"]
fn atoms_are_told_apart_by_predicate_not_name() {
    let m = net(&[0], &[(0, 0, 1)]);
    let g = explore(&m, Mode::Terminal);
    let zero = F::state("p", |s| *s == 0);
    let one = F::state("p", |s| *s == 1);
    let step = F::step("p", |_, a: Option<&(u8, u8)>, _| a.is_some());
    expect(&g, &zero.clone().and(!one.clone()), &[], Holds);
    expect(&g, &one.clone().always().eventually(), &[], Holds);
    expect(&g, &zero.clone().always().eventually(), &[], Fails);
    expect(&g, &step.clone().and(step.next()), &[], Fails);
    // A contradiction and its negation, sharing both operands.
    let never = zero.clone().and(one).and(!zero);
    expect(&g, &never.clone().eventually(), &[], Fails);
    expect(&g, &(!never).always(), &[], Holds);
}

#[test]
#[ignore = "needs the Lasso worker"]
fn several_roots_and_terminal_states() {
    let m = net(&[3, 0, 3], &[(0, 0, 1), (3, 0, 4), (4, 0, 4)]);
    for mode in [Mode::Terminal, Mode::Tlc] {
        let g = explore(&m, mode);
        assert_eq!(g.initial().len(), 2);
        let done = at(1).or(at(4));
        expect(&g, &done.clone().eventually(), &[weak(0)], Holds);
        let unfair = if mode == Mode::Tlc { Fails } else { Holds };
        expect(&g, &done.eventually(), &[], unfair);
        expect(&g, &at(4).eventually(), &[weak(0)], Fails);
        expect(&g, &at(1).eventually(), &[weak(0)], Fails);
        // Only state 1 is terminal. From there every step is a stutter.
        expect(&g, &at(1).leads_to(stutter().always()), &[], Holds);
    }
}

/// An evaluator of LTL that shares nothing with either engine or with `Graph::holds`: it reads the definitions
/// literally on a word whose position i is followed by i + 1, or by `entry` after the last.
enum Term {
    State(u8),
    Step(u8),
    Not(Box<Term>),
    And(Box<Term>, Box<Term>),
    Or(Box<Term>, Box<Term>),
    Next(Box<Term>),
    Until(Box<Term>, Box<Term>),
    Release(Box<Term>, Box<Term>),
    Weak(Box<Term>, Box<Term>),
    Leads(Box<Term>, Box<Term>),
    Always(Box<Term>),
    Eventually(Box<Term>),
}
impl Term {
    /// A step predicate that depends on the source, the label and the target.
    fn step(mask: u8, from: u8, label: u8, to: u8) -> bool {
        mask >> ((from + label + 3 * to) % 8) & 1 == 1
    }
    fn random(r: &mut StdRng, depth: u8) -> Self {
        use Term::*;
        if depth == 0 || r.random_range(0..6) == 0 {
            let mask = r.random();
            return if r.random() { State(mask) } else { Step(mask) };
        }
        let mut sub = || Box::new(Self::random(r, depth - 1));
        let (a, b) = (sub(), sub());
        match r.random_range(0..10) {
            0 => Not(a),
            1 => And(a, b),
            2 => Or(a, b),
            3 => Next(a),
            4 => Until(a, b),
            5 => Release(a, b),
            6 => Weak(a, b),
            7 => Leads(a, b),
            8 => Always(a),
            _ => Eventually(a),
        }
    }
    fn formula(&self) -> F {
        use Term::*;
        match self {
            State(m) => {
                let m = *m;
                F::state("s", move |s| m >> s & 1 == 1)
            }
            Step(m) => {
                let m = *m;
                F::step("a", move |s: &u8, a: Option<&(u8, u8)>, t: &u8| {
                    Self::step(m, *s, a.map_or(7, |a| a.0), *t)
                })
            }
            Not(a) => !a.formula(),
            And(a, b) => a.formula().and(b.formula()),
            Or(a, b) => a.formula().or(b.formula()),
            Next(a) => a.formula().next(),
            Until(a, b) => a.formula().until(b.formula()),
            Release(a, b) => a.formula().release(b.formula()),
            Weak(a, b) => a.formula().weak_until(b.formula()),
            Leads(a, b) => a.formula().leads_to(b.formula()),
            Always(a) => a.formula().always(),
            Eventually(a) => a.formula().eventually(),
        }
    }
    /// The value at every position. The letter at i is (state, label), with label 7 for a stutter.
    fn eval(&self, word: &[(u8, u8)], entry: usize) -> Vec<bool> {
        use Term::*;
        let n = word.len();
        let after = |i: usize| if i + 1 == n { entry } else { i + 1 };
        // Every position reachable from i occurs within n steps.
        let ahead = |i: usize| std::iter::successors(Some(i), move |&j| Some(after(j))).take(n + 1);
        let sub = |f: &Term| f.eval(word, entry);
        let all = |f: &dyn Fn(usize) -> bool| (0..n).map(f).collect::<Vec<_>>();
        let until = |a: &[bool], b: &[bool], i: usize| {
            ahead(i).find(|&j| b[j] || !a[j]).is_some_and(|j| b[j])
        };
        match self {
            State(m) => all(&|i| m >> word[i].0 & 1 == 1),
            Step(m) => all(&|i| Self::step(*m, word[i].0, word[i].1, word[after(i)].0)),
            Not(a) | Next(a) | Always(a) | Eventually(a) => {
                let a = sub(a);
                match self {
                    Not(_) => all(&|i| !a[i]),
                    Next(_) => all(&|i| a[after(i)]),
                    Always(_) => all(&|i| ahead(i).all(|j| a[j])),
                    _ => all(&|i| ahead(i).any(|j| a[j])),
                }
            }
            And(a, b) | Or(a, b) | Until(a, b) | Release(a, b) | Weak(a, b) | Leads(a, b) => {
                let (a, b) = (sub(a), sub(b));
                match self {
                    And(..) => all(&|i| a[i] && b[i]),
                    Or(..) => all(&|i| a[i] || b[i]),
                    Until(..) => all(&|i| until(&a, &b, i)),
                    Weak(..) => all(&|i| until(&a, &b, i) || ahead(i).all(|j| a[j])),
                    Leads(..) => all(&|i| ahead(i).all(|j| !a[j] || ahead(j).any(|k| b[k]))),
                    // b holds up to and including the first a, or forever.
                    _ => all(&|i| {
                        let first = ahead(i).position(|j| a[j]).unwrap_or(n);
                        ahead(i).take(first + 1).all(|j| b[j])
                    }),
                }
            }
        }
    }
}

/// A model with a single run has one right answer for every formula.
#[test]
#[ignore = "needs the Lasso worker"]
fn single_runs_against_the_definitions() {
    let mut r = StdRng::seed_from_u64(20261224);
    let mut counts = [0; 2];
    for _ in 0..80 {
        let n = r.random_range(1..=6u8);
        let entry = r.random_range(0..n);
        let labels: Vec<u8> = (0..n).map(|_| r.random_range(0..4)).collect();
        // Sometimes the run ends in a terminal state, which then stutters.
        let ends = entry == n - 1 && r.random();
        let mut word: Vec<_> = (0..n).zip(labels).collect();
        if ends {
            word[n as usize - 1].1 = 7;
        }
        let steps: Vec<_> = word
            .iter()
            .filter(|w| w.1 != 7)
            .map(|&(s, a)| (s, a, if s + 1 == n { entry } else { s + 1 }))
            .collect();
        let m = net(&[0], &steps);
        let g = explore(&m, Mode::Terminal);
        let mut session = g
            .assuming(&[])
            .with_backend(Backend::Both, LassoOptions::default());
        for _ in 0..40 {
            let term = Term::random(&mut r, 3);
            let truth = term.eval(&word, entry as usize)[0];
            let report = session.check(&term.formula());
            assert_eq!(report.is_verified(), truth, "{m:?} {report}");
            assert_eq!(report.consensus, Some(Consensus::Agree), "{m:?} {report}");
            counts[truth as usize] += 1;
        }
    }
    println!("seed 20261224: {} fail, {} hold", counts[0], counts[1]);
    assert!(counts.iter().all(|&n| n > 800));
}

/// Branching models with parallel steps, any formula and mixed fairness. The engines must agree everywhere.
#[test]
#[ignore = "needs the Lasso worker"]
fn random_models_formulas_and_fairness() {
    let seed = std::env::var("LASSO_SEED").map_or(97531, |s| s.parse().unwrap());
    let models = std::env::var("LASSO_MODELS").map_or(150, |s| s.parse().unwrap());
    let mut r = StdRng::seed_from_u64(seed);
    let mut counts = [0; 3];
    let mut parallel = 0;
    for case in 0..models {
        let n = r.random_range(1..=5u8);
        let count = r.random_range(0..=2 * n as usize + 2);
        let mut steps: Vec<_> = (0..count)
            .map(|_| {
                (
                    r.random_range(0..n),
                    r.random_range(0..4),
                    r.random_range(0..n),
                )
            })
            .collect();
        // Now and then a row with many parallel steps, some of which no formula tells apart.
        if r.random_range(0..4) == 0 {
            let ends = (r.random_range(0..n), r.random_range(0..n));
            steps.extend((0..12).map(|_| (ends.0, r.random_range(0..4), ends.1)));
        }
        let init: Vec<_> = (0..r.random_range(1..=2))
            .map(|_| r.random_range(0..n))
            .collect();
        let m = net(&init, &steps);
        let g = explore(
            &m,
            if r.random() {
                Mode::Tlc
            } else {
                Mode::Terminal
            },
        );
        parallel += (0..g.states().len()).any(|s| {
            let mut to: Vec<_> = g.edges(s).iter().map(|e| e.to).collect();
            to.sort_unstable();
            to.windows(2).any(|w| w[0] == w[1])
        }) as usize;
        let fs: Vec<_> = (0..r.random_range(0..=3))
            .map(|_| {
                let class = if r.random() { strong } else { weak }(r.random_range(0..4));
                let mask: u8 = r.random();
                match r.random_range(0..4) {
                    0 => class.enabled(move |s| mask >> s & 1 == 1),
                    _ => class,
                }
            })
            .collect();
        let mut session = g
            .assuming(&fs)
            .with_backend(Backend::Both, LassoOptions::default())
            .replaying();
        for _ in 0..40 {
            let term = Term::random(&mut r, 3);
            let report = session.check(&term.formula());
            assert_eq!(
                report.consensus,
                Some(Consensus::Agree),
                "seed {seed} case {case} {m:?} {report}"
            );
            counts[outcome(&report.verdict) as usize] += 1;
        }
    }
    let [holds, fails, vacuous] = counts;
    println!(
        "seed {seed}: {models} models, {parallel} with parallel steps, {holds} hold, {fails} fail, {vacuous} without fair runs"
    );
    assert!(parallel * 4 > models && holds > models && fails > models && vacuous > 0);
}

#[test]
#[ignore = "needs the Lasso worker"]
fn predicates_are_evaluated_once() {
    let m = alternating();
    let g = explore(&m, Mode::Tlc);
    let calls = Rc::new(Cell::new([0; 3]));
    let count = |i: usize| {
        let calls = calls.clone();
        move || {
            let mut n = calls.get();
            n[i] += 1;
            calls.set(n);
        }
    };
    let (state, step, taken) = (count(0), count(1), count(2));
    let p = F::state("goal", move |s| {
        state();
        *s == 2
    });
    let a = F::step("real", move |_, a: Option<&(u8, u8)>, _| {
        step();
        a.is_some()
    });
    let fs = [Fairness::weak(
        "clock",
        move |_: &u8, _: &(u8, u8), _: &u8| {
            taken();
            true
        },
    )];
    let mut session = g
        .assuming(&fs)
        .with_backend(Backend::Lasso, LassoOptions::default());
    let truth = F::constant(true).or(p.clone()).or(a.clone());
    assert!(session.check(&truth).is_verified());
    // Three states, seven steps of which four are real. Validating the fair run looks at a few more.
    let first = calls.get();
    let stats = g.stats();
    assert_eq!((stats.states, stats.edges), (3, 7));
    assert!(first[0] >= 3 && first[1] >= 7 && first[2] >= 4);
    // The same atoms again, in other formulas: nothing is evaluated.
    for f in [p.clone().or(!p.clone()), a.clone().or(!a.clone()).always()] {
        assert!(session.check(&f).is_verified());
    }
    assert_eq!(calls.get(), first);
    // A new atom is evaluated even if it has the name of an old one.
    assert!(
        !session
            .check(&F::state("goal", |s| *s == 9).eventually())
            .is_verified()
    );
    assert!(
        session
            .check(&F::state("goal", |_| true).eventually())
            .is_verified()
    );
    // Dropping a formula must not let another take over its cached values through a reused address.
    for i in 0..200u8 {
        let f = F::state("recycled", move |_| i % 2 == 0);
        assert_eq!(session.check(&f).is_verified(), i % 2 == 0, "{i}");
    }
}

#[test]
#[ignore = "needs the Lasso worker"]
fn sessions_are_independent() {
    let reports: Vec<_> = std::thread::scope(|scope| {
        let jobs: Vec<_> = (0..4u8)
            .map(|k| {
                scope.spawn(move || {
                    let m = net(&[0], &[(0, k, 1), (1, 0, 1)]);
                    let g = explore(&m, Mode::Terminal);
                    let mut session = g
                        .assuming(&[])
                        .with_backend(Backend::Lasso, LassoOptions::default());
                    (0..20).all(|i| session.check(&by(i % 4)).is_verified() == (i % 4 == k))
                })
            })
            .collect();
        jobs.into_iter().map(|j| j.join().unwrap()).collect()
    });
    assert_eq!(reports, [true; 4]);
    // Two sessions of one thread, interleaved.
    let (a, b) = (net(&[0], &[]), net(&[1], &[]));
    let (ga, gb) = (explore(&a, Mode::Tlc), explore(&b, Mode::Tlc));
    let mut sa = ga
        .assuming(&[])
        .with_backend(Backend::Lasso, LassoOptions::default());
    let mut sb = gb
        .assuming(&[])
        .with_backend(Backend::Lasso, LassoOptions::default());
    for _ in 0..3 {
        assert!(sa.check(&at(0).always()).is_verified());
        assert!(!sb.check(&at(0).always()).is_verified());
    }
}

#[test]
#[ignore = "needs the Lasso worker"]
fn limits_are_kept_or_refused() {
    let m = alternating();
    let p = at(2).eventually();
    // Limits of the product mean something else to Lasso, so it does not start.
    for limits in [
        Limits {
            product_nodes: Some(1000),
            ..Limits::default()
        },
        Limits {
            product_edges: Some(1000),
            ..Limits::default()
        },
        Limits {
            bytes: Some(1 << 20),
            ..Limits::default()
        },
    ] {
        let g = Graph::explore(&m, Mode::Tlc, limits).unwrap();
        let r = g.check_with_backend(&p, &[], Backend::Both);
        assert!(
            matches!(r.verdict, Verdict::Inconclusive(Reason::Unsupported(_))),
            "{r}"
        );
        assert_eq!(r.consensus, Some(Consensus::Incomplete));
        assert!(matches!(r.rust.unwrap().verdict, Verdict::Violated(_)));
        let lasso = r.lasso.unwrap();
        assert!(matches!(lasso.failure, Some(LassoFailure::Unsupported(_))));
        assert_eq!(lasso.worker, None);
    }
    let cancel = Arc::new(AtomicBool::new(false));
    let limits = Limits {
        cancel: Some(cancel.clone()),
        ..Limits::default()
    };
    let g = Graph::explore(&m, Mode::Tlc, limits).unwrap();
    let mut session = g
        .assuming(&[])
        .with_backend(Backend::Both, LassoOptions::default());
    assert!(session.check(&p).trace().is_some());
    cancel.store(true, std::sync::atomic::Ordering::Relaxed);
    let r = session.check(&F::constant(true));
    assert_eq!(r.verdict, Verdict::Inconclusive(Reason::Cancelled));
    assert_eq!(
        r.lasso.unwrap().verdict,
        Verdict::Inconclusive(Reason::Cancelled)
    );
    let limits = Limits {
        deadline: Some(Instant::now() + Duration::from_millis(300)),
        ..Limits::default()
    };
    let g = Graph::explore(&m, Mode::Tlc, limits).unwrap();
    std::thread::sleep(Duration::from_millis(301));
    let r = g.check_with_backend(&F::constant(true), &[], Backend::Lasso);
    assert_eq!(r.verdict, Verdict::Inconclusive(Reason::Timeout));
}

/// Lasso needs exponential time for this one. Stop it in the middle, then use the session again.
#[test]
#[ignore = "needs the Lasso worker"]
fn a_running_search_can_be_stopped() {
    let (m, hard) = searching();
    let g = explore(&m, Mode::Tlc);
    let mut session = g.assuming(&[]).with_backend(
        Backend::Lasso,
        LassoOptions::default().timeout(Duration::from_millis(500)),
    );
    let start = Instant::now();
    let r = session.check(&hard);
    assert_eq!(r.verdict, Verdict::Inconclusive(Reason::Timeout), "{r}");
    assert!(start.elapsed() < Duration::from_secs(5));
    assert!(session.check(&at(0)).is_verified());
}

/// Eight states in a clique around 0, and a formula whose automaton is huge.
fn searching() -> (Net, F) {
    let steps = (0..8).map(|i| (0, 0, i)).chain((1..8).map(|i| (i, 0, 0)));
    let m = net(&[0], &steps.collect::<Vec<_>>());
    let p = !F::all((0..8).flat_map(|i| {
        (0..3).map(move |j| {
            let rest = at((i + j) % 8).next().until(at((i + 3) % 8));
            at(i).until(rest).eventually()
        })
    }));
    (m, p)
}

/// Killing a wrapper does not kill the worker behind it, just as a killed caller cannot stop its worker. The
/// worker has to notice by itself that nobody waits for its answer, in the middle of a search.
#[test]
#[cfg(target_os = "linux")]
#[ignore = "needs the Lasso worker"]
fn an_abandoned_worker_stops() {
    use std::os::unix::fs::PermissionsExt;
    let (m, p) = searching();
    let g = explore(&m, Mode::Tlc);
    let real = g
        .assuming(&[])
        .with_backend(Backend::Lasso, LassoOptions::default())
        .warm_up()
        .unwrap()
        .executable;
    let dir = std::env::temp_dir().join(format!("lasso-wrapper-{}", std::process::id()));
    std::fs::create_dir(&dir).unwrap();
    // The link gives the worker a name of its own in the process table.
    std::os::unix::fs::symlink(real, dir.join("worker")).unwrap();
    let wrapper = dir.join("wrapper");
    std::fs::write(&wrapper, "#!/bin/sh\n\"${0%/*}/worker\"\nexit\n").unwrap();
    std::fs::set_permissions(&wrapper, std::fs::Permissions::from_mode(0o700)).unwrap();
    let running = || {
        let name = dir.join("worker").into_os_string().into_encoded_bytes();
        let files = std::fs::read_dir("/proc").unwrap();
        files
            .filter_map(|e| std::fs::read(e.ok()?.path().join("cmdline")).ok())
            .filter(|c| c.split(|b| *b == 0).next() == Some(&name))
            .count()
    };
    let options = LassoOptions::default()
        .executable(&wrapper)
        .timeout(Duration::from_millis(500));
    let mut session = g.assuming(&[]).with_backend(Backend::Lasso, options);
    session.warm_up().unwrap();
    assert_eq!(running(), 1);
    let r = session.check(&p);
    assert_eq!(r.verdict, Verdict::Inconclusive(Reason::Timeout), "{r}");
    let start = Instant::now();
    while running() > 0 {
        assert!(
            start.elapsed() < Duration::from_secs(5),
            "it still searches"
        );
        std::thread::sleep(Duration::from_millis(20));
    }
    std::fs::remove_dir_all(dir).unwrap();
}

/// Steps that a query cannot tell apart cost it nothing, however many there are.
#[test]
#[ignore = "needs the Lasso worker"]
fn many_parallel_steps() {
    let steps: Vec<_> = (0..40u8)
        .flat_map(|s| {
            let on = (s, 0, (s + 1) % 40);
            (0..250).map(move |k| (s, k, s)).chain([on])
        })
        .collect();
    let m = net(&[0], &steps);
    let g = explore(&m, Mode::Tlc);
    let start = Instant::now();
    expect(&g, &F::constant(true).always(), &[], Holds);
    expect(&g, &at(39).eventually(), &[], Fails);
    // Now some matter: a violation has to take two of the 251 loops of one state again and again.
    let gf = |f: F| f.eventually().always();
    expect(&g, &!gf(by(7)).and(gf(by(200))), &[], Fails);
    expect(&g, &gf(by(7)).implies(gf(by(200))), &[strong(200)], Holds);
    assert!(
        start.elapsed() < Duration::from_secs(20),
        "{:?}",
        start.elapsed()
    );
}

/// Validating a counterexample counts towards the time limit too.
#[test]
#[ignore = "needs the Lasso worker"]
fn sharing_does_not_slow_validation_down() {
    let m = net(&[0], &[(0, 0, 0)]);
    let g = explore(&m, Mode::Terminal);
    let p = (0..200).fold(at(1), |f, _| f.clone().or(f));
    let start = Instant::now();
    let v = g.check(&p, &[]);
    let Verdict::Violated(t) = v else { panic!() };
    assert_eq!(g.holds(&t, &p), Some(false));
    // Lasso would have to write this one out.
    let r = g.check_with_backend(&p, &[], Backend::Both);
    assert_eq!(r.consensus, Some(Consensus::Incomplete));
    assert!(start.elapsed() < Duration::from_secs(5));
}

#[test]
#[ignore = "needs the Lasso worker"]
fn an_impure_predicate_does_not_spoil_other_queries() {
    let m = net(&[0], &[(0, 0, 0)]);
    let g = explore(&m, Mode::Terminal);
    let flips = Cell::new(false);
    let bad = F::state("flips", move |_| flips.replace(!flips.get()));
    let mut s = g
        .assuming(&[])
        .with_backend(Backend::Lasso, LassoOptions::default());
    for _ in 0..2 {
        s.check(&bad);
        s.check(&!bad.clone());
        assert!(s.check(&at(1)).trace().is_some());
        assert!(s.check(&at(0)).is_verified());
    }
}

#[test]
#[ignore = "needs the Lasso worker"]
fn impure_predicates_are_noticed() {
    let m = net(&[0], &[(0, 0, 0)]);
    let g = explore(&m, Mode::Terminal);
    let flips = Cell::new(false);
    let p = F::state("flips", move |_| flips.replace(!flips.get()));
    let r = g.check_with_backend(&p, &[], Backend::Lasso);
    assert!(matches!(
        r.verdict,
        Verdict::Inconclusive(Reason::Internal(_))
    ));
    let failure = r.lasso.unwrap().failure.unwrap();
    assert_eq!(failure, LassoFailure::Impure("flips".into()));
}

#[test]
#[ignore = "needs the Lasso worker"]
fn a_worker_can_be_started_early() {
    let m = alternating();
    let g = explore(&m, Mode::Tlc);
    let mut session = g
        .assuming(&[])
        .with_backend(Backend::Lasso, LassoOptions::default());
    let info = session.warm_up().unwrap();
    assert_eq!((info.lasso.as_str(), info.protocol), (LASSO_REVISION, 1));
    let r = session.check(&at(0)).lasso.unwrap();
    assert!(r.times.startup.is_zero() && r.worker == Some(info));
}

/// `Graph::all_violations_with` can ask Lasso. The groups are those that the
/// default engine finds, and both say that there are no others.
#[test]
#[ignore = "needs the Lasso worker"]
fn all_groups_of_violations() {
    let mut r = StdRng::seed_from_u64(9);
    let mut several = 0;
    for _ in 0..100 {
        let n = r.random_range(2..8u8);
        let steps: Vec<_> = (0..r.random_range(3..18))
            .map(|_| {
                let end = r.random_range(0..n);
                (r.random_range(0..n), r.random_range(0..3u8), end)
            })
            .collect();
        let m = net(&[0], &steps);
        let g = explore(&m, Mode::Tlc);
        let p = at(r.random_range(1..8u8)).eventually();
        let fs = [if r.random() { strong(0) } else { weak(0) }];
        let mut session = g
            .assuming(&fs)
            .with_backend(Backend::Lasso, LassoOptions::default());
        let real = |_: &u8, a: Option<&(u8, u8)>, _: &u8| a.is_some();
        let label = |_: &u8, a: Option<&(u8, u8)>, _: &u8| a.unwrap().0;
        for rule in [Rule::settles(|s: &u8| *s), Rule::first_step(real, label)] {
            let list = |v: Violations<Option<u8>>| {
                let mut keys: Vec<_> = v.groups.iter().map(|g| g.key).collect();
                keys.sort();
                (keys, v.coverage)
            };
            let rust = list(g.all_violations(&p, &fs, &rule, 99, 2));
            let ask = |q: &F| session.check(q).verdict;
            assert_eq!(rust, list(g.all_violations_with(&p, &fs, &rule, 99, ask)));
            several += usize::from(rust.0.len() > 1);
        }
    }
    assert!(several > 50, "{several}");
}
