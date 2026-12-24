//! Every group of a temporal property, against known answers and brute force.
#![cfg(feature = "temporal")]
use rand::{RngExt, SeedableRng, rngs::StdRng};
use stateright::{Model, temporal::*};
use std::collections::HashSet;

/// Labelled edges (source, action, target).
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
type G<'a> = Graph<'a, Labelled>;
type P = Formula<u8, (char, u8)>;
type F = Fairness<u8, (char, u8)>;
fn keys<K: Clone + std::hash::Hash + Eq>(v: &Violations<K>) -> HashSet<K> {
    let keys: HashSet<_> = v.groups.iter().map(|g| g.key.clone()).collect();
    assert_eq!(keys.len(), v.groups.len(), "a key twice");
    keys
}
fn odd(s: &u8) -> bool {
    s % 2 == 1
}

#[test]
fn faults_in_one_component_are_told_apart() {
    // 0 and 2 are good. 'a' and 'b' break them, and everything is one component.
    let steps = vec![(0, 'a', 1), (0, 'n', 2), (2, 'b', 1), (1, 'r', 0)];
    let m = Labelled(vec![0], steps);
    let g = Graph::explore(&m, Mode::Terminal, Limits::default()).unwrap();
    let p = P::state("even", |s| !odd(s)).always();
    let sampled = g.sample_violations(&p, &[], 2, |t| {
        g.first_step(t, |s, _, t| !odd(s) && odd(t))
            .unwrap()
            .1
            .unwrap()
            .0
    });
    assert_eq!(
        (sampled.groups.len(), sampled.coverage),
        (1, Coverage::AtLeast)
    );
    let rule = Rule::first_break(|s| !odd(s), |_, a: Option<&(char, u8)>, _| a.unwrap().0);
    let all = g.all_violations(&p, &[], &rule, 10, 2);
    assert_eq!(keys(&all), [Some('a'), Some('b')].into());
    assert_eq!(all.coverage, Coverage::Complete);
    // Exactly as many as there are, one fewer, and none.
    assert_eq!(
        g.all_violations(&p, &[], &rule, 2, 2).coverage,
        Coverage::Complete
    );
    let one = g.all_violations(&p, &[], &rule, 1, 2);
    assert_eq!((one.groups.len(), one.coverage), (1, Coverage::AtLeast));
    let none = g.all_violations(&p, &[], &rule, 0, 2);
    assert_eq!((none.groups.len(), none.coverage), (0, Coverage::AtLeast));
    assert!(
        g.all_violations(&P::constant(true), &[], &rule, 0, 2)
            .verified()
    );
}

#[test]
fn a_wrong_rule_is_an_error_and_not_a_loop() {
    let m = Labelled(vec![0], vec![(0, 'a', 1), (0, 'b', 3)]);
    let g = Graph::explore(&m, Mode::Terminal, Limits::default()).unwrap();
    let p = P::state("even", |s| !odd(s)).always();
    let end = |g: &Graph<'_, Labelled>, t: &Trace| g.states()[t.cycle[0].0];
    let invalid = |v: Violations<u8>, groups| {
        assert!(
            matches!(v.coverage, Coverage::Stopped(Reason::Invalid(_))),
            "{v:?}"
        );
        assert_eq!(v.groups.len(), groups);
    };
    // The formula covers nothing.
    let rule = Rule::new(end, |_: &[u8]| P::constant(false));
    invalid(g.all_violations(&p, &[], &rule, 9, 2), 0);
    // Two runs that the formula tells apart get the same key.
    let first = std::cell::Cell::new(None);
    let rule = Rule::new(
        |g: &Graph<'_, Labelled>, t: &Trace| {
            first.set(first.get().or(Some(end(g, t))));
            0
        },
        |_: &[u8]| {
            let known = first.get().unwrap();
            P::state("known", move |s| *s == known).eventually()
        },
    );
    invalid(g.all_violations(&p, &[], &rule, 9, 2), 1);
}

#[test]
fn another_checker_is_not_trusted_with_traces() {
    let m = Labelled(vec![0], vec![(0, 'a', 1), (0, 'b', 2)]);
    let g = Graph::explore(&m, Mode::Terminal, Limits::default()).unwrap();
    let p = P::state("even", |s| !odd(s)).always();
    let rule = Rule::settles(|s: &u8| *s);
    let all = g.all_violations_with(&p, &[], &rule, 9, |q| g.check_parallel(q, &[], 3));
    assert_eq!(
        (keys(&all), all.coverage),
        ([Some(1)].into(), Coverage::Complete)
    );
    let good = Trace {
        start: 0,
        prefix: vec![(0, 1)],
        cycle: vec![(2, 0)],
    };
    assert_eq!(g.holds(&good, &p), Some(true));
    let wrong = |v: Verdict| {
        g.all_violations_with(&p, &[], &rule, 9, |_| v.clone())
            .coverage
    };
    let internal = |c| matches!(c, Coverage::Stopped(Reason::Internal(_)));
    assert!(internal(wrong(Verdict::Violated(good))));
    assert!(internal(wrong(Verdict::Unreachable)));
    assert_eq!(
        wrong(Verdict::Inconclusive(Reason::Timeout)),
        Coverage::Stopped(Reason::Timeout)
    );
    // The same trace again, which the wider formula allows.
    let Verdict::Violated(t) = g.check(&p, &[]) else {
        panic!()
    };
    let stuck = g.all_violations_with(&p, &[], &rule, 9, |_| Verdict::Violated(t.clone()));
    assert!(internal(stuck.coverage) && stuck.groups.len() == 1);
}

#[test]
fn interruption_and_infeasible_assumptions() {
    let cancel = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false));
    let m = Labelled(vec![0], vec![(0, 'a', 1), (0, 'b', 3)]);
    let limits = Limits {
        cancel: Some(cancel.clone()),
        ..Limits::default()
    };
    let g = Graph::explore(&m, Mode::Terminal, limits).unwrap();
    let p = P::state("even", |s| !odd(s)).always();
    let rule = Rule::settles(|s: &u8| *s);
    let never = [F::weak("never", |_, _, _| false).enabled(|_| true)];
    let all = g.all_violations(&p, &never, &rule, 9, 2);
    assert_eq!(all.coverage, Coverage::Stopped(Reason::NoFairBehavior));
    // What was found before an interruption stays.
    let mut left = 1;
    let all = g.all_violations_with(&p, &[], &rule, 9, |q| {
        if left == 0 {
            cancel.store(true, std::sync::atomic::Ordering::Relaxed)
        }
        left -= 1;
        g.check(q, &[])
    });
    assert_eq!(all.groups.len(), 1);
    assert_eq!(all.coverage, Coverage::Stopped(Reason::Cancelled));
}

fn random_model(r: &mut StdRng) -> Labelled {
    let n = r.random_range(1..7u8);
    let edges = (0..r.random_range(0..14))
        .map(|_| {
            let name = b'a' + r.random_range(0..3u8);
            (r.random_range(0..n), name as char, r.random_range(0..n))
        })
        .collect();
    let init = (0..r.random_range(1..3)).map(|_| r.random_range(0..n));
    Labelled(init.collect(), edges)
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

/// Visit every lasso with a prefix and a cycle of bounded length.
fn lassos(g: &G, prefix: usize, cycle: usize, visit: &mut impl FnMut(&Trace)) {
    fn go(
        g: &G,
        path: &mut Vec<Hop>,
        at: usize,
        split: Option<usize>,
        left: [usize; 2],
        start: usize,
        visit: &mut impl FnMut(&Trace),
    ) {
        match split {
            None => {
                go(g, path, at, Some(path.len()), left, start, visit);
                if left[0] == 0 {
                    return;
                }
                for (k, e) in g.edges(at).iter().enumerate() {
                    path.push((at, k));
                    go(g, path, e.to, None, [left[0] - 1, left[1]], start, visit);
                    path.pop();
                }
            }
            Some(n) => {
                if path.len() > n && path[n].0 == at {
                    visit(&Trace {
                        start,
                        prefix: path[..n].to_vec(),
                        cycle: path[n..].to_vec(),
                    });
                }
                if left[1] == 0 {
                    return;
                }
                for (k, e) in g.edges(at).iter().enumerate() {
                    path.push((at, k));
                    go(g, path, e.to, split, [left[0], left[1] - 1], start, visit);
                    path.pop();
                }
            }
        }
    }
    for &i in g.initial() {
        go(g, &mut vec![], i, None, [prefix, cycle], i, visit)
    }
}

/// No violating lasso has a key that is missing. Every key listed has a genuine
/// trace, so with this the list is exact as far as lassos were enumerated.
#[test]
fn no_group_is_missing() {
    let cases = std::env::var("EXCLUDE_CASES").map_or(400, |n| n.parse().unwrap());
    let mut r = StdRng::seed_from_u64(5);
    let (mut lists, mut several, mut unsettled, mut tried) = (0, 0, 0, 0);
    for case in 0..cases {
        let m = random_model(&mut r);
        let mode = [Mode::Terminal, Mode::Tlc][r.random_range(0..2)];
        let g = Graph::explore(&m, mode, Limits::default()).unwrap();
        if g.stats().edges > 10 {
            continue;
        }
        let p = random_formula(&mut r, 2);
        let fs: Vec<F> = (0..r.random_range(0..2))
            .map(|_| {
                let name = (b'a' + r.random_range(0..3u8)) as char;
                let taken = move |_: &u8, a: &(char, u8), _: &u8| a.0 == name;
                if r.random() {
                    F::strong(name, taken)
                } else {
                    F::weak(name, taken)
                }
            })
            .collect();
        let rules: [Rule<Labelled, Option<u8>>; 3] = [
            Rule::first_break(
                |s| !odd(s),
                |_, a: Option<&(char, u8)>, _| a.unwrap().0 as u8,
            ),
            Rule::settles(|s: &u8| s % 3),
            Rule::first_step(
                |_, a: Option<&(char, u8)>, _| a.is_none_or(|a| a.0 != 'c'),
                |s, _, _| *s,
            ),
        ];
        // The same three, written once more from their description.
        let name = |i: usize, t: &Trace| -> Option<u8> {
            let hops = || {
                t.prefix
                    .iter()
                    .chain(&t.cycle)
                    .map(|&(s, k)| (s, &g.edges(s)[k]))
            };
            let at = |i: usize| g.states()[i];
            match i {
                0 => hops()
                    .find(|(s, e)| at(*s) % 2 == 0 && at(e.to) % 2 == 1)
                    .map(|(_, e)| e.action.unwrap().0 as u8),
                1 => {
                    let kinds: HashSet<_> = t.cycle.iter().map(|h| at(h.0) % 3).collect();
                    (kinds.len() == 1).then(|| *kinds.iter().next().unwrap())
                }
                _ => hops()
                    .find(|(_, e)| e.action.is_none_or(|a| a.0 != 'c'))
                    .map(|(s, _)| at(s)),
            }
        };
        let truth = g.check(&p, &fs);
        let found: Vec<_> = rules
            .iter()
            .map(|x| g.all_violations(&p, &fs, x, 99, 2))
            .collect();
        let mut sets = vec![];
        for (i, all) in found.iter().enumerate() {
            match &truth {
                Verdict::Verified => assert!(all.verified()),
                Verdict::Violated(_) => {
                    assert_eq!(all.coverage, Coverage::Complete, "case {case}");
                    assert!(!all.groups.is_empty());
                }
                Verdict::Inconclusive(r) => assert_eq!(all.coverage, Coverage::Stopped(r.clone())),
                v => panic!("{v:?}"),
            }
            // One check at a time gives the same list as sampling first.
            let slow = g.all_violations_with(&p, &fs, &rules[i], 99, |q| g.check(q, &fs));
            assert_eq!((keys(&slow), &slow.coverage), (keys(all), &all.coverage));
            for x in &all.groups {
                assert!(g.replay(&x.trace) && g.fair(&x.trace, &fs));
                assert_eq!(g.holds(&x.trace, &p), Some(false));
                assert_eq!(name(i, &x.trace), x.key, "case {case} rule {i}");
            }
            let set = keys(all);
            several += usize::from(set.len() > 1);
            unsettled += usize::from(i == 1 && set.contains(&None));
            sets.push(set);
        }
        lists += 1;
        lassos(&g, 3, 3, &mut |t| {
            tried += 1;
            // A run whose keys are all listed proves nothing, so leave it out.
            if let Some(i) = (0..3).find(|&i| !sets[i].contains(&name(i, t))) {
                let violates = g.fair(t, &fs) && g.holds(t, &p) == Some(false);
                assert!(!violates, "case {case} rule {i} {t:?}");
            }
        });
    }
    println!(
        "{lists} models, {several} lists with several groups, {unsettled} unsettled, {tried} lassos"
    );
    assert!(several > cases / 5 && unsettled > cases / 50);
}
