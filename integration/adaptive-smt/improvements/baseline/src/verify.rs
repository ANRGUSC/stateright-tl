//! Exhaustive small-scope checks that the variants answer the same question.
use crate::free::{search, target, Base, Canon, Free};
use crate::native::direct::{self, Flatten};
use crate::{engine, native, tally, with_model};
use stateright::temporal::{Limits, Mode, Symmetry};
use stateright::{Checker, Model, StateRecorder};
use std::{collections::HashSet, fmt::Debug, hash::Hash};

/// The states whose property BFS evaluates.
fn visited<M>(m: M, limit: Option<usize>, threads: usize) -> HashSet<M::State>
where
    M: Model + Send + Sync + 'static,
    M::State: Clone + Debug + Hash + Eq + Send + Sync,
    M::Action: Clone + PartialEq + Debug + Send + Sync,
{
    let (recorder, states) = StateRecorder::new_with_accessor();
    let mut b = m.checker().threads(threads).visitor(recorder);
    if let Some(limit) = limit {
        b = b.target_max_depth(limit);
    }
    let c = b.spawn_bfs().join();
    assert!(c.is_done() && c.discoveries().is_empty());
    states().into_iter().collect()
}

/// Every state within `depth` steps by plain layered search over the published
/// transitions, using neither Stateright's BFS nor its depth limit.
fn layers<M: Base>(m: &M, depth: u32) -> HashSet<M::State> {
    let mut layer: HashSet<_> = m.init_states().into_iter().collect();
    let mut all = HashSet::new();
    for step in 0..=depth {
        for s in &layer {
            let mut s = s.clone();
            M::strip(&mut s);
            all.insert(s);
        }
        let mut next = HashSet::new();
        for s in layer.iter().filter(|_| step < depth) {
            let mut actions = vec![];
            m.actions(s, &mut actions);
            next.extend(actions.into_iter().filter_map(|a| m.next_state(s, a)));
        }
        layer = next;
    }
    all
}

/// Compare every variant at depths 0..=max. Returns (states compared, length of
/// the shortest violation, limits one too small that missed a violation).
fn compare<M: Base>(make: impl Fn(u32) -> M, max: u32) -> (usize, Option<usize>, usize) {
    let graph = |sym| Free {
        inner: make(1),
        sym,
        check: false,
    };
    let checked = |sym| Free::new(make(1), sym);
    let (mut compared, mut shortest, mut missed) = (0, None, 0);
    let mut previous = HashSet::new();
    for d in 0..=max {
        let expected = layers(&make(d), d);
        assert!(visited(graph(None), Some(target(d)), 1) == expected);
        // One less visits exactly the states of the previous depth. (A limit
        // of 1 at depth 0 visits nothing.)
        assert!(visited(graph(None), Some(target(d) - 1), 1) == previous);
        compared += expected.len();

        let (path, _) = search(make(d), None, 1);
        let length = path.map(|p| p.len());
        let bounded = search(checked(None), Some(target(d)), 1).0;
        assert_eq!(bounded.as_ref().map(Vec::len), length);
        if let Some(path) = &bounded {
            // Replay on the published model, with its depth counter.
            let m = make(d);
            let mut s = m.init_states().remove(0);
            for (i, &a) in path.iter().enumerate() {
                assert!(m.ok(&s), "violation before step {i}");
                s = m.next_state(&s, a).unwrap();
            }
            assert!(!m.ok(&s));
        }
        if length.is_some() && search(checked(None), Some(target(d) - 1), 1).0.is_none() {
            assert_eq!(length, Some(d as usize));
            missed += 1;
        }
        shortest = shortest.or(length);
        assert_eq!(length, shortest);

        if make(1).symmetric() {
            let quotient = graph(Some(Canon::On));
            let image: HashSet<_> = expected
                .iter()
                .map(|s| quotient.normal(s.clone()))
                .collect();
            assert!(visited(quotient, Some(target(d)), 1) == image);
            let reduced = search(checked(Some(Canon::On)), Some(target(d)), 1).0;
            assert_eq!(reduced.map(|p| p.len()), length);
        }
        previous = expected;
    }
    // At this depth the state space must be exhausted, so the fixpoint has the
    // same states and verdict. Four threads must agree on the verdict.
    assert!(visited(graph(None), None, 1) == previous, "raise max");
    assert!(visited(graph(None), None, 4) == previous);
    let found = search(checked(None), None, 1).0;
    assert_eq!(found.map(|p| p.len()), shortest);
    let found = search(checked(None), None, 4).0;
    assert_eq!(found.is_some(), shortest.is_some());
    if make(1).symmetric() {
        let found = search(checked(Some(Canon::On)), None, 1).0;
        assert_eq!(found.map(|p| p.len()), shortest);
    }
    (compared, shortest, missed)
}

/// The enum-free Raft and Reno models have the same states, transitions and
/// shortest violation. `make(check)` builds one.
fn compare_direct<M: Flatten>(name: &str, n: u32, mutant: bool, make: impl Fn(bool) -> M) {
    let states = visited(make(false), None, 1).into_iter().collect();
    let states = make(false).compare(states);
    let published = || native::case(name, n, 1, mutant);
    let graph = Free {
        inner: published(),
        sym: None,
        check: false,
    };
    let expected: HashSet<_> = visited(graph, None, 1)
        .iter()
        .map(|s| format!("{s:?}"))
        .collect();
    assert!(states == expected);
    let length = search(Free::new(published(), None), None, 1)
        .0
        .map(|p| p.len());
    assert_eq!(search(make(true), None, 1).0.map(|p| p.len()), length);
    assert_eq!(length.is_some(), mutant);
}

/// Stateright's own bisimulation audit of a canonicalizer.
fn audit<M: Base>(m: M, how: Canon) -> bool {
    let m = Free::new(m, None);
    let canon = |s: &M::State| {
        let mut s = s.clone();
        M::canon(&mut s, how);
        s
    };
    let symmetry = Symmetry::new(&m, canon);
    let ok = |s: &M::State| m.inner.ok(s);
    symmetry
        .audit(Mode::Terminal, Limits::default(), ok, |_, _, _| ())
        .is_ok()
}

/// Does a depth limit on four threads skip states that one thread visits?
fn thread_cutoff() {
    let limit = Some(target(7));
    let graph = || Free {
        inner: engine::case("allocation", 10, 1, false),
        sym: None,
        check: false,
    };
    let exact = visited(graph(), limit, 1);
    let mut least = exact.len();
    let mut inexact = 0;
    for _ in 0..20 {
        let got = visited(graph(), limit, 4);
        assert!(got.is_subset(&exact));
        inexact += usize::from(got.len() < exact.len());
        least = least.min(got.len());
    }
    println!(
        "4 threads with a depth limit: {inexact}/20 runs skipped states (worst {least} of {})",
        exact.len()
    );
}

pub fn all() {
    let scopes = [
        ("ack", 4, 7),
        ("allocation", 4, 8),
        ("queue", 4, 8),
        ("monitor", 3, 9),
        ("lock", 4, 4),
        ("malachite", 5, 6),
        ("raft", 16, 5),
        ("reno", 16, 7),
    ];
    let (mut total, mut missed) = (0, 0);
    for (name, n, max) in scopes {
        for mutant in [false, true] {
            let (states, shortest, skipped) = compare_named(name, n, mutant, max);
            assert_eq!(shortest.is_some(), mutant, "{name} mutant={mutant}");
            println!(
                "{name} N={n} D=0..{max} mutant={mutant} states={states} shortest={shortest:?}"
            );
            total += states;
            missed += skipped;
        }
    }
    println!("{missed}/8 mutants missed at their shortest length by target_max_depth(D+1)");
    assert_eq!(missed, 8);
    for (name, n) in [("ack", 5), ("allocation", 5), ("lock", 5), ("malachite", 5)] {
        for mutant in [false, true] {
            assert!(with_model!(name, n, 1, mutant, |m| audit(m, Canon::On)));
        }
    }
    for (name, n) in [("allocation", 4), ("malachite", 4)] {
        assert!(!with_model!(name, n, 1, false, |m| audit(m, Canon::Broken)));
    }
    println!("symmetry audits passed; both broken canonicalizers rejected");
    for n in [16, 512] {
        for mutant in [false, true] {
            compare_direct("raft", n, mutant, |check| direct::raft(n, mutant, check));
            compare_direct("reno", n, mutant, |check| direct::reno(n, mutant, check));
        }
    }
    println!("enum-free Raft and Reno match on every transition at 16 and 512 inputs");
    thread_cutoff();
    println!("PASS {total} states compared");
}

fn compare_named(name: &str, n: u32, mutant: bool, max: u32) -> (usize, Option<usize>, usize) {
    match name {
        "raft" | "reno" => compare(|d| native::case(name, n, d, mutant), max),
        "malachite" => compare(|d| tally::case::<5>(d, mutant), max),
        _ => compare(|d| engine::case(name, n, d, mutant), max),
    }
}
