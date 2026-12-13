//! Acceptance tests for the adapter. Run them in release mode through `run.py`.
use crate::model::*;
use stateright::temporal::*;
use stateright::Model;
use std::collections::HashMap;
use std::sync::Arc;

fn graph(m: &Tendermint) -> Graph<'_, Tendermint> {
    Graph::parallel(m, Mode::Tlc, Limits::default(), 4).expect("complete graph")
}

/// Weak fairness of honest steps: deliveries of honest messages, timers and value answers.
fn honest_steps(m: &Arc<Tendermint>) -> Fairness<State, Action> {
    let m = m.clone();
    Fairness::weak("honest steps", move |s, a, _| !m.adversarial(s, a))
}

/// With four honest validators and timers that wait for the network, every fair run decides
/// in round 0 and all decisions agree. Without fairness the scheduler may stutter forever.
#[test]
fn honest_synchronous_run_decides_in_round_zero() {
    for sched in [Sched::Batch, Sched::Turn] {
        let m = Arc::new(Tendermint::new(Config {
            faulty: 0,
            sched,
            early_budget: Some(0),
            ..Config::default()
        }));
        let g = graph(&m);
        assert_eq!(g.invariant(props::agreement), Verdict::Verified);
        assert_eq!(g.invariant(props::no_fault), Verdict::Verified);
        assert_eq!(g.invariant(|s| props::max_round(s) == 0), Verdict::Verified);
        let decided = Formula::state("all decided", props::all_decided).eventually();
        assert_eq!(g.check(&decided, &[honest_steps(&m)]), Verdict::Verified);
        assert!(matches!(g.check(&decided, &[]), Verdict::Violated(_)));
    }
}

/// A one-third quorum is unsafe with one faulty validator. The checker must find the
/// disagreement, or the adversary is too weak to trust a positive result.
#[test]
fn weak_quorum_breaks_agreement() {
    let m = Tendermint::new(Config {
        faulty: 0b0001,
        quorum: (1, 3),
        sched: Sched::Turn,
        early_budget: Some(0),
        adversary_budget: Some(6),
        adversary_nil: false,
        adversary_any_round: false,
        ..Config::default()
    });
    let g = graph(&m);
    let Verdict::Violated(t) = g.invariant(props::agreement) else {
        panic!("expected a disagreement")
    };
    assert!(g.replay(&t));
    // The same adversary cannot break the real two-thirds quorum.
    let m = Tendermint::new(Config {
        quorum: (2, 3),
        ..m.cfg.clone()
    });
    assert_eq!(graph(&m).invariant(props::agreement), Verdict::Verified);
}

fn small() -> Vec<Config> {
    vec![
        Config {
            faulty: 0b1000,
            sched: Sched::Batch,
            early_budget: Some(0),
            adversary_nil: false,
            ..Config::default()
        },
        Config {
            faulty: 0b0001,
            max_round: 1,
            sched: Sched::Turn,
            early_budget: Some(1),
            adversary_budget: Some(2),
            adversary_certificates: true,
            ..Config::default()
        },
        Config {
            faulty: 0b0100,
            sched: Sched::Unordered,
            adversary_budget: Some(2),
            ..Config::default()
        },
    ]
}

/// Visit up to `cap` states, breadth first or depth first, and call `f` on every transition.
fn walk(
    m: &Tendermint,
    cap: usize,
    deep: bool,
    mut f: impl FnMut(&State, Action, &State, Option<&State>),
) {
    let mut seen: HashMap<State, ()> = HashMap::new();
    let mut queue = std::collections::VecDeque::from(m.init_states());
    for s in &queue {
        seen.insert(s.clone(), ());
    }
    let mut visited = 0;
    while let Some(s) = if deep {
        queue.pop_back()
    } else {
        queue.pop_front()
    } {
        visited += 1;
        if visited > cap {
            break;
        }
        let mut actions = vec![];
        m.actions(&s, &mut actions);
        for a in actions {
            let t = m.next_state(&s, a).unwrap();
            let kept = seen.get_key_value(&t).map(|(k, _)| k.clone());
            f(&s, a, &t, kept.as_ref());
            if kept.is_none() {
                seen.insert(t.clone(), ());
                queue.push_back(t);
            }
        }
    }
}

/// The snapshot must determine behavior. Whenever two different input histories reach the
/// same state identity, require the same enabled actions and the same successors, broadcasts
/// included.
#[test]
fn merged_states_agree() {
    for cfg in small() {
        let m = Tendermint::new(cfg);
        let mut merged = 0usize;
        walk(&m, 60_000, false, |_, _, t, kept| {
            let Some(kept) = kept else { return };
            let same = (kept.nodes.iter().zip(&t.nodes)).all(|(x, y)| x.hist == y.hist);
            if same || merged >= 30_000 {
                return;
            }
            merged += 1;
            let (mut left, mut right) = (vec![], vec![]);
            m.actions(kept, &mut left);
            m.actions(t, &mut right);
            assert_eq!(left, right);
            for a in left {
                assert!(m.next_state(kept, a) == m.next_state(t, a), "{a:?}");
            }
        });
        assert!(merged > 1000, "only {merged} merged pairs were compared");
    }
}

/// The model halts a validator once it decides. On every deciding step, check that the real
/// driver then ignores every message, timer and value of the model.
#[test]
fn decided_driver_stays_silent() {
    for cfg in small() {
        let m = Tendermint::new(cfg);
        let mut checked = 0usize;
        walk(&m, 60_000, true, |s, a, t, _| {
            let (Action::Deliver { to, .. } | Action::Drain { to }) = a else {
                return;
            };
            let before = s.nodes.iter().find(|n| n.addr == to).unwrap();
            let after = t.nodes.iter().find(|n| n.addr == to).unwrap();
            if before.halt == Halt::Running && after.halt == Halt::Decided && checked < 5_000 {
                assert!(m.silent_after(before, a, s));
                checked += 1;
            }
        });
        assert!(checked > 100, "only {checked} decisions were checked");
    }
}
