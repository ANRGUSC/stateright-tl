//! One round/phase of the real pinned Malachite VoteCount; no driver.
#[path = "../../../malachite/context.rs"]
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
const PROPERTY: &str = "quorum implies sufficient distinct first-vote power";

// Independent specification: strictly > 2/3 of unit voting power.
const fn required(validators: usize) -> usize {
    2 * validators / 3 + 1
}

// Action 0..2*V = (validator = action/2, value = 1 + action%2).
#[derive(Clone, Debug, PartialEq, Eq)]
struct State<const V: usize> {
    depth: u8,
    tally: VoteCount<Mc>,
    // Independent oracle: first value seen for each validator, zero if unseen.
    first: [u8; V],
}

impl<const V: usize> Hash for State<V> {
    fn hash<H: Hasher>(&self, h: &mut H) {
        self.depth.hash(h);
        self.first.hash(h);
        // Include the real implementation's state, not just the oracle.
        // Only values 1,2 are ever added, and addresses are ordered.
        self.tally.validator_addresses.hash(h);
        weights(self).hash(h);
    }
}

fn initial<const V: usize>() -> State<V> {
    State {
        depth: 0,
        tally: VoteCount::new(),
        first: [0; V],
    }
}

fn weights<const V: usize>(s: &State<V>) -> [u64; 2] {
    [1, 2].map(|v| s.tally.get(&NilOrVal::Val(Val(v))))
}

fn threshold(wrong: bool) -> ThresholdParam {
    if wrong {
        // Local negative control: >1/3, not the default >2/3 (2 vs 3 of 4).
        ThresholdParam::F_PLUS_ONE
    } else {
        ThresholdParams::default().quorum
    }
}

fn quorums<const V: usize>(s: &State<V>, wrong: bool) -> [bool; 2] {
    [1, 2].map(|v| {
        s.tally
            .is_threshold_met(Threshold::Value(Val(v)), threshold(wrong), V as u64)
    })
}

fn safe<const V: usize>(s: &State<V>, wrong: bool) -> bool {
    quorums(s, wrong)
        .iter()
        .enumerate()
        .all(|(i, q)| !q || s.first.iter().filter(|&&v| v == i as u8 + 1).count() >= required(V))
}

fn deliver<const V: usize>(s: &State<V>, action: u8, depth: u8) -> (State<V>, u64) {
    assert!((action as usize) < 2 * V && s.depth < depth);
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

struct Tally<const V: usize> {
    wrong: bool,
    depth: u8,
}

impl<const V: usize> Model for Tally<V> {
    type State = State<V>;
    type Action = u8;
    fn init_states(&self) -> Vec<State<V>> {
        vec![initial()]
    }
    fn actions(&self, s: &State<V>, out: &mut Vec<u8>) {
        if s.depth < self.depth {
            out.extend(0..(2 * V) as u8);
        }
    }
    fn next_state(&self, s: &State<V>, a: u8) -> Option<State<V>> {
        Some(deliver(s, a, self.depth).0)
    }
    fn properties(&self) -> Vec<Property<Self>> {
        vec![Property::always(PROPERTY, |m, s| safe(s, m.wrong))]
    }
}

fn expected_states(v: usize, depth: u8) -> (usize, usize) {
    // At depth d>0: sum(C(v,k)*2^k, k=1..min(v,d)).
    let mut total = 1;
    let mut layer = 1;
    let mut transitions = 0;
    let mut term = 1;
    let mut nonempty = 0;
    for d in 1..=depth as usize {
        transitions += layer * 2 * v;
        if d <= v {
            term = term * (v - d + 1) * 2 / d;
            nonempty += term;
        }
        layer = nonempty;
        total += layer;
    }
    (total, transitions)
}

fn check<const V: usize>(wrong: bool, depth: u8) {
    let q = ThresholdParams::default().quorum;
    assert_eq!((q.numerator, q.denominator), (2, 3));
    assert_eq!(q.min_expected(V as u64), required(V) as u64);
    let start = Instant::now();
    let c = Tally::<V> { wrong, depth }
        .checker()
        .threads(1)
        .spawn_bfs()
        .join();
    let failed = c.discovery(PROPERTY).is_some();
    assert_eq!(failed, wrong);
    assert!(c.is_done());
    if !wrong {
        let (states, transitions) = expected_states(V, depth);
        assert_eq!(c.unique_state_count(), states);
        assert_eq!(c.state_count(), transitions + 1);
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
fn emit<const V: usize>(s: &State<V>, path: &mut String, returned: i64, depth: u8) {
    let [a, b] = weights(s);
    let [qa, qb] = quorums(s, false);
    println!(
        "{path},{a},{b},{},{},{},{returned}",
        s.tally.sum(),
        u8::from(qa),
        u8::from(qb)
    );
    if s.depth < depth {
        for action in 0..(2 * V) as u8 {
            let (next, weight) = deliver(s, action, depth);
            path.push(char::from(b'0' + action));
            emit(&next, path, weight as i64, depth);
            path.pop();
        }
    }
}

fn replay<const V: usize>(actions: &str, depth: u8) {
    let mut s = initial::<V>();
    let mut violation = false;
    for a in actions.bytes() {
        assert!(a >= b'0' && ((a - b'0') as usize) < 2 * V);
        s = deliver(&s, a - b'0', depth).0;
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

fn scaling<const V: usize>(mode: &str, depth: u8, args: &[String]) {
    assert!(depth > 0 && depth <= 24);
    match mode {
        "scale" => check::<V>(false, depth),
        "scale-mutant" => check::<V>(true, depth),
        "scale-prefixes" => emit(&initial::<V>(), &mut String::new(), -1, depth),
        "scale-replay" => replay::<V>(&args[4], depth),
        _ => panic!("unknown scale mode"),
    }
}

fn main() {
    let args: Vec<_> = std::env::args().collect();
    match args[1].as_str() {
        "check" => check::<N>(false, DEPTH),
        "mutant" => check::<N>(true, DEPTH),
        "prefixes" => emit(&initial::<N>(), &mut String::new(), -1, DEPTH),
        "replay" => replay::<N>(&args[2], DEPTH),
        mode if mode.starts_with("scale") => {
            let depth = args[3].parse().unwrap();
            match args[2].parse::<usize>().unwrap() {
                4 => scaling::<4>(mode, depth, &args),
                5 => scaling::<5>(mode, depth, &args),
                6 => scaling::<6>(mode, depth, &args),
                7 => scaling::<7>(mode, depth, &args),
                8 => scaling::<8>(mode, depth, &args),
                9 => scaling::<9>(mode, depth, &args),
                10 => scaling::<10>(mode, depth, &args),
                11 => scaling::<11>(mode, depth, &args),
                12 => scaling::<12>(mode, depth, &args),
                _ => panic!("validator count must be 4..=12"),
            }
        }
        _ => panic!("unknown mode"),
    }
}
