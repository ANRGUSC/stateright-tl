//! All violations, grouped, against known answers and brute force.
#![cfg(feature = "temporal")]
use rand::{RngExt, SeedableRng, rngs::StdRng};
use stateright::{Model, temporal::*};
use std::collections::{HashMap, HashSet};

/// Two workers, a lock and jobs, with three faults that can be fixed one by one.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct Jobs {
    held: [bool; 2],
    jobs: u8,
    done: u8,
    up: bool,
    restarts: u8,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Act {
    Lock(usize),
    Steal(usize),
    Unlock(usize),
    Submit,
    Finish,
    Refund,
    Crash,
    Restart,
}
struct Shop {
    fixed: [bool; 3],
}
impl Model for Shop {
    type State = Jobs;
    type Action = Act;
    fn init_states(&self) -> Vec<Jobs> {
        vec![Jobs {
            held: [false; 2],
            jobs: 0,
            done: 0,
            up: true,
            restarts: 0,
        }]
    }
    fn actions(&self, s: &Jobs, out: &mut Vec<Act>) {
        if !s.up {
            return out.push(Act::Restart);
        }
        for i in 0..2 {
            if s.held == [false; 2] {
                out.push(Act::Lock(i))
            }
            if s.held[i] {
                out.push(Act::Unlock(i))
            }
            // Fault 1, only after two restarts: take a lock that is held.
            if !self.fixed[0] && s.restarts == 2 && s.held[1 - i] && !s.held[i] {
                out.push(Act::Steal(i))
            }
        }
        if s.jobs < 3 {
            out.push(Act::Submit)
        }
        if s.done < s.jobs {
            out.push(Act::Finish)
        }
        // Fault 2: count a job twice.
        if !self.fixed[1] && s.done == 3 {
            out.push(Act::Refund)
        }
        out.push(Act::Crash)
    }
    fn next_state(&self, s: &Jobs, a: Act) -> Option<Jobs> {
        let mut n = *s;
        match a {
            Act::Lock(i) | Act::Steal(i) => n.held[i] = true,
            Act::Unlock(i) => n.held[i] = false,
            Act::Submit => n.jobs += 1,
            Act::Finish | Act::Refund => n.done += 1,
            Act::Crash => {
                // Fault 3: lose the jobs if worker 0 holds the lock.
                if s.held[0] && !self.fixed[2] {
                    n.jobs = 0
                }
                n.held = [false; 2];
                n.up = false
            }
            Act::Restart => {
                n.up = true;
                n.restarts = (s.restarts + 1).min(2)
            }
        }
        Some(n)
    }
}
fn ok(s: &Jobs) -> bool {
    s.held != [true; 2] && s.done <= s.jobs
}
fn fault(a: &Act) -> &'static str {
    match a {
        Act::Steal(_) => "steal",
        Act::Refund => "refund",
        Act::Crash => "crash",
        _ => "other",
    }
}

/// Exactly the faults that are present, for every combination of them.
#[test]
fn seeded_faults_are_told_apart() {
    for bits in 0..8 {
        let fixed = [0, 1, 2].map(|i| bits >> i & 1 == 1);
        let mut expected: Vec<_> = ["steal", "refund", "crash"]
            .into_iter()
            .zip(fixed)
            .filter_map(|(name, fixed)| (!fixed).then_some(name))
            .collect();
        expected.sort();
        let m = Shop { fixed };
        let g = Graph::explore(&m, Mode::Tlc, Limits::default()).unwrap();
        let all = g.invariant_violations(ok, |_, a, _| a.map(fault));
        let mut keys: Vec<_> = all.groups.iter().map(|g| g.key.unwrap()).collect();
        keys.sort();
        assert_eq!(
            (keys, &all.coverage),
            (expected.clone(), &Coverage::Complete)
        );
        assert_eq!(all.verified(), expected.is_empty());
        assert_eq!(all.verified(), g.invariant(ok) == Verdict::Verified);
        for group in &all.groups {
            assert!(g.replay(&group.trace) && !group.follows);
            let &(s, k) = group.trace.prefix.last().unwrap();
            assert!(ok(&g.states()[s]) && !ok(&g.states()[g.edges(s)[k].to]));
        }
        // The temporal overview sees some of them, never another one.
        let p = Formula::state("ok", ok).always();
        let some = g.sample_violations(&p, &[], 2, |t| {
            let broke = g.first_step(t, |s, _, n| ok(s) && !ok(n));
            fault(broke.unwrap().1.unwrap())
        });
        assert!(some.groups.iter().all(|g| expected.contains(&g.key)));
        assert_eq!(some.groups.is_empty(), expected.is_empty());
        assert_eq!(some.verified(), expected.is_empty());
        assert_eq!(some.coverage == Coverage::AtLeast, !expected.is_empty());
    }
}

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

#[test]
fn consequences_are_marked() {
    // 1 is bad. 2 is good again, and only then can 'b' break it.
    let m = Labelled(
        vec![0],
        vec![(0, 'a', 1), (1, 'r', 2), (2, 'b', 3), (2, 'a', 1)],
    );
    let g = Graph::explore(&m, Mode::Terminal, Limits::default()).unwrap();
    let all = g.invariant_violations(|s| s % 2 == 0, |_, a, _| a.unwrap().0);
    let brief: Vec<_> = all
        .groups
        .iter()
        .map(|g| (g.key, g.seen, g.follows))
        .collect();
    assert_eq!(brief, [('a', 2, false), ('b', 1, true)]);
    assert_eq!(all.groups[1].trace.prefix, [(0, 0), (1, 0), (2, 0)]);
}

#[test]
fn initial_states_deadlocks_and_steps() {
    let m = Labelled(
        vec![7, 0],
        vec![(0, 'a', 1), (0, 'b', 1), (0, 'b', 2), (2, 'c', 0)],
    );
    for mode in [Mode::Terminal, Mode::Tlc] {
        let g = Graph::explore(&m, mode, Limits::default()).unwrap();
        let by = |s: &u8, a: Option<&(char, u8)>, t: &u8| (*s, a.map(|a| a.0), *t);
        let all = g.invariant_violations(|s| *s != 7, by);
        assert_eq!(all.groups.len(), 1);
        assert_eq!(all.groups[0].key, (7, None, 7));
        assert!(all.groups[0].trace.prefix.is_empty() && g.connected(&all.groups[0].trace));
        // Both ways into 1, and 7, where nothing leads.
        let all = g.deadlock_violations(|_| false, |_, a, t| (a.map(|a| a.0), *t));
        let keys: Vec<_> = all.groups.iter().map(|g| g.key).collect();
        assert_eq!(keys, [(None, 7), (Some('a'), 1), (Some('b'), 1)]);
        assert!(g.deadlock_violations(|s| [1, 7].contains(s), by).verified());
        let all = g.step_violations(|_, a, _| a.0 != 'b', |_, a, _| *a);
        let brief: Vec<_> = all
            .groups
            .iter()
            .map(|g| (g.key, g.seen, g.follows))
            .collect();
        assert_eq!(brief, [(('b', 1), 1, false), (('b', 2), 1, false)]);
    }
}

#[test]
fn interruption_is_never_complete() {
    let cancel = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false));
    let m = Labelled(vec![0], vec![(0, 'a', 1), (1, 'b', 0)]);
    let limits = Limits {
        cancel: Some(cancel.clone()),
        ..Limits::default()
    };
    let g = Graph::explore(&m, Mode::Terminal, limits).unwrap();
    cancel.store(true, std::sync::atomic::Ordering::Relaxed);
    let stopped = Coverage::Stopped(Reason::Cancelled);
    let p = P::constant(true);
    for all in [
        g.invariant_violations(|_| true, |_, _, _| ()),
        g.step_violations(|_, _, _| true, |_, _, _| ()),
        g.deadlock_violations(|_| true, |_, _, _| ()),
        g.sample_violations(&p, &[], 1, |_| ()),
    ] {
        assert!(!all.verified());
        assert_eq!(all.coverage, stopped);
    }
    // Zero workers and assumptions that no run meets are not answers either.
    cancel.store(false, std::sync::atomic::Ordering::Relaxed);
    let none = g.sample_violations(&p, &[], 0, |_| ());
    assert!(matches!(
        none.coverage,
        Coverage::Stopped(Reason::Invalid(_))
    ));
    let never = [Fairness::weak("never", |_: &u8, _: &(char, u8), _: &u8| false).enabled(|_| true)];
    let none = g.sample_violations(&p, &never, 2, |_| ());
    assert_eq!(none.coverage, Coverage::Stopped(Reason::NoFairBehavior));
}

fn random_model(r: &mut StdRng) -> Labelled {
    let n = r.random_range(1..8u8);
    let edges = (0..r.random_range(0..16))
        .map(|_| {
            let name = b'a' + r.random_range(0..3u8);
            (r.random_range(0..n), name as char, r.random_range(0..n))
        })
        .collect();
    let init = (0..r.random_range(1..3)).map(|_| r.random_range(0..n));
    Labelled(init.collect(), edges)
}

/// Shortest distance in steps to every state, by relaxation, over allowed steps.
fn distance(g: &G, start: impl Fn(u8) -> bool, step: impl Fn(u8, u8) -> bool) -> Vec<usize> {
    let n = g.states().len();
    let mut d = vec![usize::MAX; n];
    for &i in g.initial() {
        if start(g.states()[i]) {
            d[i] = 0
        }
    }
    for _ in 0..n {
        for i in 0..n {
            for e in g.edges(i) {
                if d[i] < usize::MAX && step(g.states()[i], g.states()[e.to]) {
                    d[e.to] = d[e.to].min(d[i] + 1)
                }
            }
        }
    }
    d
}

#[test]
fn invariant_groups_match_brute_force() {
    let mut r = StdRng::seed_from_u64(1);
    for case in 0..20_000 {
        let m = random_model(&mut r);
        let mode = [Mode::Terminal, Mode::Tlc][r.random_range(0..2)];
        let g = Graph::explore(&m, mode, Limits::default()).unwrap();
        let mask: u8 = r.random();
        let good = |s: u8| mask >> s & 1 == 1;
        let fresh = distance(&g, good, |s, t| good(s) && good(t));
        let any = distance(&g, |_| true, |_, _| true);
        // Key: how many, the shortest without and with an earlier violation.
        let mut expected: HashMap<Option<char>, (usize, usize, usize)> = HashMap::new();
        let mut note = |key, plain: usize, all: usize| {
            let x = expected.entry(key).or_insert((0, usize::MAX, usize::MAX));
            *x = (x.0 + 1, x.1.min(plain), x.2.min(all));
        };
        for &i in g.initial() {
            if !good(g.states()[i]) {
                note(None, 0, 0)
            }
        }
        for (i, &s) in g.states().iter().enumerate() {
            for e in g.edges(i) {
                if good(s) && !good(g.states()[e.to]) {
                    let plain = fresh[i].saturating_add(1);
                    note(e.action.map(|a| a.0), plain, any[i] + 1)
                }
            }
        }
        let all = g.invariant_violations(|s| good(*s), |_, a, _| a.map(|a| a.0));
        assert_eq!(all.coverage, Coverage::Complete);
        assert_eq!(
            all.verified(),
            g.invariant(|s| good(*s)) == Verdict::Verified
        );
        assert_eq!(all.groups.len(), expected.len(), "case {case}");
        for group in &all.groups {
            let (seen, plain, any) = expected[&group.key];
            assert_eq!(group.seen, seen);
            assert_eq!(group.follows, plain == usize::MAX);
            let len = if group.follows { any } else { plain };
            assert_eq!(group.trace.prefix.len(), len, "case {case}");
            assert!(g.replay(&group.trace));
        }
    }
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

/// The overview agrees with the verified checker on whether there is anything,
/// and every trace stands on its own. Workers do not change the result.
#[test]
fn samples_are_genuine() {
    let mut r = StdRng::seed_from_u64(2);
    let (mut several, mut clean, mut violated) = (0, 0, 0);
    for case in 0..20_000 {
        let m = random_model(&mut r);
        let g = Graph::explore(&m, Mode::Tlc, Limits::default()).unwrap();
        let p = random_formula(&mut r, 3);
        let fs: Vec<_> = (0..r.random_range(0..3))
            .map(|_| {
                let name = (b'a' + r.random_range(0..3u8)) as char;
                let taken = move |_: &u8, a: &(char, u8), _: &u8| a.0 == name;
                if r.random() {
                    Fairness::strong(name, taken)
                } else {
                    Fairness::weak(name, taken)
                }
            })
            .collect();
        let seen = std::cell::RefCell::new(HashSet::new());
        let by = |t: &Trace| {
            assert!(g.replay(t) && g.fair(t, &fs) && g.holds(t, &p) == Some(false));
            let mut on: Vec<_> = t.cycle.iter().map(|h| h.0).collect();
            on.sort_unstable();
            on.dedup();
            seen.borrow_mut().insert(on.clone());
            on
        };
        let one = g.sample_violations(&p, &fs, 1, by);
        assert_eq!(one.groups.len(), seen.borrow().len());
        for workers in [2, 5] {
            assert_eq!(
                one,
                g.sample_violations(&p, &fs, workers, by),
                "case {case}"
            );
        }
        match g.check(&p, &fs) {
            Verdict::Verified => assert!(one.verified()),
            Verdict::Violated(_) => {
                assert!(!one.groups.is_empty() && one.coverage == Coverage::AtLeast)
            }
            Verdict::Inconclusive(r) => assert_eq!(one.coverage, Coverage::Stopped(r)),
            v => panic!("{v:?}"),
        }
        several += usize::from(one.groups.len() > 1);
        clean += usize::from(one.verified());
        violated += usize::from(!one.groups.is_empty());
    }
    println!("{violated} violated, {several} of them with several groups, {clean} verified");
    assert!(several > 500 && clean > 500);
}

/// For "the goal is reached" the components are those of the graph without the
/// goal, so all of them have to turn up, each with a shortest trace seen.
#[test]
fn every_component_is_sampled() {
    let mut r = StdRng::seed_from_u64(3);
    let mut several = 0;
    for case in 0..10_000 {
        let m = random_model(&mut r);
        let g = Graph::explore(&m, Mode::Terminal, Limits::default()).unwrap();
        let goal = r.random_range(0..8u8);
        let n = g.states().len();
        let avoids = |i: usize| g.states()[i] != goal;
        // Which states are linked by at least one step that avoids the goal.
        let mut link = vec![vec![false; n]; n];
        for i in (0..n).filter(|&i| avoids(i)) {
            for e in g.edges(i) {
                link[i][e.to] = avoids(e.to)
            }
        }
        for k in 0..n {
            for i in 0..n {
                for j in 0..n {
                    link[i][j] |= link[i][k] && link[k][j]
                }
            }
        }
        let root = |i: usize| (0..n).find(|&j| link[i][j] && link[j][i]);
        let start = |i: &&usize| avoids(**i);
        let expected: HashSet<_> = (0..n)
            .filter(|&i| {
                g.initial()
                    .iter()
                    .filter(start)
                    .any(|&s| s == i || link[s][i])
            })
            .filter_map(root)
            .collect();
        let p = Formula::state("goal", move |s| *s == goal).eventually();
        let found = g.sample_violations(&p, &[], 2, |t| root(t.cycle[0].0).unwrap());
        let keys: HashSet<_> = found.groups.iter().map(|g| g.key).collect();
        assert_eq!(keys, expected, "case {case}");
        assert!(found.groups.iter().all(|g| g.seen == 1));
        several += usize::from(keys.len() > 1);

        let least = std::cell::Cell::new(usize::MAX);
        let one = g.sample_violations(&p, &[], 2, |t| {
            least.set(least.get().min(t.prefix.len() + t.cycle.len()))
        });
        if let [only] = &one.groups[..] {
            assert_eq!(
                only.trace.prefix.len() + only.trace.cycle.len(),
                least.get()
            );
            assert_eq!(only.seen, expected.len());
        }
    }
    assert!(several > 500, "{several}");
}
