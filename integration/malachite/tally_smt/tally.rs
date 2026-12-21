//! One round/phase of the real pinned Malachite VoteCount; no driver.
#[path = "../context.rs"]
#[allow(dead_code)]
mod context;

use context::{Addr, Mc, Val, HEIGHT};
use malachitebft_core_types::{
    Context, NilOrVal, Round, Threshold, ThresholdParam, ThresholdParams,
};
use malachitebft_core_votekeeper::count::VoteCount;
use stateright::{Checker, Model, Property};
use std::{
    hash::{Hash, Hasher},
    time::Instant,
};

const N: usize = 4;
const DEPTH: u8 = 4;
const TOTAL: u64 = N as u64;
// Independent specification: strictly > 2/3 of four unit weights.
const REQUIRED: usize = 3;
const PROPERTY: &str = "quorum implies distinct first-vote power >= 3";

// Action 0..7 = (validator = action/2, value = 1 + action%2).
#[derive(Clone, Debug, PartialEq, Eq)]
struct State {
    depth: u8,
    tally: VoteCount<Mc>,
    // Independent oracle: first value seen for each validator, zero if unseen.
    first: [u8; N],
}

impl Hash for State {
    fn hash<H: Hasher>(&self, h: &mut H) {
        self.depth.hash(h);
        self.first.hash(h);
        // Include the real implementation's state, not just the oracle.
        // Only values 1,2 are ever added, and addresses are ordered.
        self.tally.validator_addresses.hash(h);
        weights(self).hash(h);
    }
}

fn initial() -> State {
    State {
        depth: 0,
        tally: VoteCount::new(),
        first: [0; N],
    }
}

fn weights(s: &State) -> [u64; 2] {
    [1, 2].map(|v| s.tally.get(&NilOrVal::Val(Val(v))))
}

fn threshold(wrong: bool) -> ThresholdParam {
    if wrong {
        // Local negative control: >1/3 (2 of 4), not the default >2/3.
        ThresholdParam::F_PLUS_ONE
    } else {
        ThresholdParams::default().quorum
    }
}

fn quorums(s: &State, wrong: bool) -> [bool; 2] {
    [1, 2].map(|v| {
        s.tally
            .is_threshold_met(Threshold::Value(Val(v)), threshold(wrong), TOTAL)
    })
}

fn safe(s: &State, wrong: bool) -> bool {
    quorums(s, wrong)
        .iter()
        .enumerate()
        .all(|(i, q)| !q || s.first.iter().filter(|&&v| v == i as u8 + 1).count() >= REQUIRED)
}

fn deliver(s: &State, action: u8) -> (State, u64) {
    assert!(action < 8 && s.depth < DEPTH);
    let mut next = s.clone();
    let validator = action / 2;
    let value = action % 2 + 1;
    let vote = Mc.new_prevote(
        HEIGHT,
        Round::new(0),
        NilOrVal::Val(Val(value)),
        Addr(validator),
    );
    let returned = next.tally.add(&vote, 1);
    if next.first[validator as usize] == 0 {
        next.first[validator as usize] = value;
    }
    next.depth += 1;
    (next, returned)
}

struct Tally {
    wrong: bool,
}

impl Model for Tally {
    type State = State;
    type Action = u8;
    fn init_states(&self) -> Vec<State> {
        vec![initial()]
    }
    fn actions(&self, s: &State, out: &mut Vec<u8>) {
        if s.depth < DEPTH {
            out.extend(0..8);
        }
    }
    fn next_state(&self, s: &State, a: u8) -> Option<State> {
        Some(deliver(s, a).0)
    }
    fn properties(&self) -> Vec<Property<Self>> {
        vec![Property::always(PROPERTY, |m, s| safe(s, m.wrong))]
    }
}

fn check(wrong: bool) {
    let start = Instant::now();
    let c = Tally { wrong }.checker().threads(1).spawn_bfs().join();
    let failed = c.discovery(PROPERTY).is_some();
    assert_eq!(failed, wrong);
    assert!(c.is_done());
    // Expected reachable distinct first-vote assignments by depth: 1,8,32,64,80.
    if !wrong {
        assert_eq!(c.unique_state_count(), 185);
        assert_eq!(c.state_count(), 841);
    }
    let elapsed = start.elapsed().as_secs_f64();
    println!(
        "result={} unique_states={} generated_states={} max_depth={} check_s={:.9}",
        if failed { "FAIL" } else { "PASS" },
        c.unique_state_count(),
        c.state_count(),
        c.max_depth(),
        elapsed
    );
}

// This is intentionally separate from the timed, merged-state safety search:
// enumerate all histories to compare the concrete outputs at every prefix.
fn emit(s: &State, path: &mut String, returned: i64) {
    let [a, b] = weights(s);
    let [qa, qb] = quorums(s, false);
    println!(
        "{path},{a},{b},{},{},{},{returned}",
        s.tally.sum(),
        u8::from(qa),
        u8::from(qb)
    );
    if s.depth < DEPTH {
        for action in 0..8 {
            let (next, weight) = deliver(s, action);
            path.push(char::from(b'0' + action));
            emit(&next, path, weight as i64);
            path.pop();
        }
    }
}

fn replay(actions: &str) {
    let mut s = initial();
    let mut violation = false;
    for a in actions.bytes() {
        assert!((b'0'..=b'7').contains(&a));
        s = deliver(&s, a - b'0').0;
        assert!(safe(&s, false));
        violation |= !safe(&s, true);
        println!(
            "action={} weights={:?} oracle={:?} default={:?} fixture={:?}",
            a - b'0',
            weights(&s),
            s.first,
            quorums(&s, false),
            quorums(&s, true)
        );
    }
    assert!(violation, "solver witness did not violate the fixture");
    println!("fixture witness replayed: FAIL; default: PASS");
}

fn main() {
    let q = ThresholdParams::default().quorum;
    assert_eq!((q.numerator, q.denominator), (2, 3));
    assert_eq!(q.min_expected(TOTAL), REQUIRED as u64);
    let args: Vec<_> = std::env::args().collect();
    match args[1].as_str() {
        "check" => check(false),
        "mutant" => check(true),
        "prefixes" => emit(&initial(), &mut String::new(), -1),
        "replay" => replay(&args[2]),
        _ => panic!("unknown mode"),
    }
}
