#![cfg(feature = "temporal")]

mod common;
use common::Net;
use stateright::temporal::{Graph, Limits, Mode, Verdict};
use stateright::{Fairness, Model, Property};

struct Progress(Net, Option<bool>);
impl Model for Progress {
    type State = u8;
    type Action = u8;
    fn init_states(&self) -> Vec<u8> {
        self.0.init_states()
    }
    fn actions(&self, s: &u8, out: &mut Vec<u8>) {
        self.0.actions(s, out)
    }
    fn next_state(&self, s: &u8, a: u8) -> Option<u8> {
        self.0.next_state(s, a)
    }
    fn properties(&self) -> Vec<Property<Self>> {
        vec![
            Property::always_reachable("possible", |_, s| *s == 1),
            Property::eventually("eventual", |_, s| *s == 1),
            Property::leads_to("response", |_, s| *s == 2, |_, s| *s == 1),
        ]
    }
    fn fairness(&self) -> Vec<Fairness<Self>> {
        match self.1 {
            None => vec![],
            Some(false) => vec![Fairness::weak(|_, a| *a == 1)],
            Some(true) => vec![Fairness::strong(|_, a| *a == 1)],
        }
    }
}

#[test]
fn reachable_trap_and_late_trigger() {
    let m = Progress(Net(vec![1], vec![(1, 2), (2, 2)], None), None);
    let g = Graph::explore(&m, Mode::Terminal, Limits::default()).unwrap();
    let results = g.properties();
    assert_eq!(results[1].1, Verdict::Verified);
    let Verdict::Violated(trap) = &results[0].1 else {
        panic!("{results:?}")
    };
    assert!(g.replay(trap) && trap.prefix.len() == 1 && trap.cycle.is_empty());
    let Verdict::Violated(late) = &results[2].1 else {
        panic!("{results:?}")
    };
    assert!(g.replay(late) && !late.cycle.is_empty());
}

#[test]
fn possible_is_distinct_from_inevitable_and_fair() {
    for (edges, fairness, holds) in [
        (vec![(2, 2), (2, 1)], None, false),
        (vec![(2, 2), (2, 1)], Some(false), true),
        (vec![(2, 0), (0, 2), (2, 1)], Some(false), false),
        (vec![(2, 0), (0, 2), (2, 1)], Some(true), true),
    ] {
        let m = Progress(Net(vec![2], edges, None), fairness);
        let g = Graph::explore(&m, Mode::Terminal, Limits::default()).unwrap();
        let results = g.properties();
        assert_eq!(results[0].1, Verdict::Verified);
        for (_, v) in &results[1..] {
            match v {
                Verdict::Verified if holds => (),
                Verdict::Violated(t) if !holds => assert!(g.replay(t)),
                _ => panic!("{results:?}"),
            }
        }
    }
}

#[test]
fn absent_trigger_and_multiple_initials() {
    let m = Progress(Net(vec![1, 0], vec![], None), None);
    let g = Graph::explore(&m, Mode::Tlc, Limits::default()).unwrap();
    let results = g.properties();
    assert!(matches!(results[0].1, Verdict::Violated(_)));
    assert_eq!(results[2].1, Verdict::Verified);
}
