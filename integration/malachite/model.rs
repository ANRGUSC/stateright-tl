//! A Stateright model whose honest validators are unmodified Malachite drivers.
//!
//! Each honest validator is a `malachitebft_core_driver::Driver`, which contains the vote
//! keeper, the proposal keeper and the Tendermint round state machine. Faulty validators have no
//! state. Their messages form a fixed alphabet that may be delivered to any honest validator at
//! any time, which covers equivocation, selective sending and withholding.
//!
//! `Driver` is neither `Clone` nor `Hash`, so a model state keeps two things per validator. The
//! input history rebuilds a driver by deterministic replay. The snapshot, read through the
//! driver's public accessors, is the validator's identity for `Eq` and `Hash`. See `Snap` for
//! what the snapshot contains and what it leaves out.
//!
//! `Run` re-implements the part of `core-consensus` that sits between the network and the driver
//! (`core-consensus/src/handle/{driver,vote,proposal,liveness,timeout}.rs` at the pinned
//! revision). Comments name the mirrored behavior.
use crate::context::*;
use malachitebft_core_driver::{Driver, Input, Output, Step, ThresholdParams};
use malachitebft_core_types::{
    EnterRoundCertificate, NilOrVal, PolkaCertificate, PolkaSignature, Round, SignedProposal,
    SignedVote, ThresholdParam, Timeout, TimeoutKind, Validity, VoteType,
};
use malachitebft_core_votekeeper::keeper::Output as Tally;
use serde::{Deserialize, Serialize};
use stateright::Model;
use std::collections::HashMap;
use std::fmt;
use std::hash::{Hash, Hasher};
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::sync::Arc;

/// Value zero encodes nil in messages and snapshots.
pub const NIL: u8 = 0;

/// A consensus message. The sender of a proposal is the proposer of its round.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
pub enum Msg {
    Proposal {
        round: u8,
        value: u8,
        /// Proof-of-lock round, or -1.
        pol: i8,
    },
    Vote {
        from: u8,
        precommit: bool,
        round: u8,
        value: u8,
    },
    /// A polka certificate: prevotes for `value` in `round` from the validators in `signers`.
    Polka { round: u8, value: u8, signers: u8 },
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
pub enum Timer {
    Propose = 1,
    Prevote = 2,
    Precommit = 4,
}
impl Timer {
    pub const ALL: [Timer; 3] = [Timer::Propose, Timer::Prevote, Timer::Precommit];
    fn kind(self) -> TimeoutKind {
        match self {
            Timer::Propose => TimeoutKind::Propose,
            Timer::Prevote => TimeoutKind::Prevote,
            Timer::Precommit => TimeoutKind::Precommit,
        }
    }
}

/// One external input to an honest validator. The history is a list of these.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum In {
    Recv(Msg),
    Timeout(Timer),
    /// The application answers a value request.
    Value(u8),
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum Action {
    Deliver {
        to: u8,
        msg: Msg,
    },
    /// Batch scheduler: the validator processes every honest message in flight to it.
    Drain {
        to: u8,
    },
    Timeout {
        node: u8,
        timer: Timer,
    },
    Value {
        node: u8,
        value: u8,
    },
    /// Turn scheduler: the validator has nothing to do and yields.
    Pass {
        node: u8,
    },
}

/// How honest steps are interleaved. Each later scheduler admits a subset of the executions of
/// the one before it, so a violation found under any of them is an execution of `Unordered`.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum Sched {
    /// Any honest message in flight may be delivered next, to any validator.
    Unordered,
    /// A validator takes all honest messages in flight to it as one batch, in a fixed order.
    /// Batch boundaries are free.
    Batch,
    /// Batches, and honest validators step in address order. A validator with nothing to do
    /// yields. An adversary message reaches a validator when it is that validator's turn, or
    /// at any time once no honest step is enabled. Early timers remain free.
    Turn,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum Halt {
    Running,
    Decided,
    /// The validator tried to enter a round beyond the bound and takes no further input.
    Exhausted,
    /// The driver returned an error or panicked.
    Fault,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Config {
    pub n: u8,
    /// Bit i is set if validator i is faulty.
    pub faulty: u8,
    /// Rounds 0..=max_round are explored.
    pub max_round: u8,
    /// Valid values are 1..=values.
    pub values: u8,
    /// The adversary may also propose value `values + 1`, which honest applications reject.
    pub invalid: bool,
    /// Honest proposers obtain any valid value from an asynchronous application. Otherwise the
    /// proposer with address a proposes `1 + a mod values` at once.
    pub app_choice: bool,
    /// An honest proposer publishes the polka certificate when it re-proposes a valid value,
    /// as `core-consensus` does.
    pub relay: bool,
    /// An honest validator that enters a round above 0 publishes the round certificate that
    /// justifies it, as `core-consensus` does. A receiver applies the certificate's votes as
    /// ordinary votes, so the model puts those votes on the network as honest broadcasts.
    pub relay_round: bool,
    /// The adversary may send genuine polka certificates: its own signature plus those of honest
    /// validators that did send the matching prevote.
    pub adversary_certificates: bool,
    /// The adversary's prevote and precommit alphabet includes nil.
    pub adversary_nil: bool,
    /// The adversary's alphabet includes precommits.
    pub adversary_precommit: bool,
    /// The adversary may send a validator messages of rounds other than the one it is in.
    pub adversary_any_round: bool,
    /// Restricted scheduler. From this round on, only timely timers fire.
    pub timely_from: Option<u8>,
    /// Timely timers expire in the order they were set, across validators. This models equal
    /// timeout durations with message delays that are small by comparison. When false, any
    /// pending timer is timely once the network is idle.
    pub timer_order: bool,
    pub sched: Sched,
    /// Bound on the number of adversary messages delivered in one execution.
    pub adversary_budget: Option<u8>,
    /// Bound on the number of timers that fire early in one execution. A timer is timely when
    /// no honest message is in flight, no value request is outstanding and, under
    /// `timer_order`, it is the oldest pending timer. Zero is a synchronous network, `None` an
    /// asynchronous one.
    pub early_budget: Option<u8>,
    pub quorum: (u64, u64),
    pub honest: (u64, u64),
}
impl Default for Config {
    fn default() -> Self {
        Self {
            n: 4,
            faulty: 0b1000,
            max_round: 0,
            values: 2,
            invalid: false,
            app_choice: false,
            relay: true,
            relay_round: true,
            adversary_certificates: false,
            adversary_nil: true,
            adversary_precommit: true,
            adversary_any_round: true,
            timely_from: None,
            timer_order: true,
            sched: Sched::Unordered,
            adversary_budget: None,
            early_budget: None,
            quorum: (2, 3),
            honest: (1, 3),
        }
    }
}
impl Config {
    pub fn is_faulty(&self, v: u8) -> bool {
        self.faulty >> v & 1 == 1
    }
    pub fn proposer(&self, round: u8) -> u8 {
        proposer_index(self.n, u32::from(round))
    }
    pub fn all_values(&self) -> u8 {
        self.values + u8::from(self.invalid)
    }
    fn thresholds(&self) -> ThresholdParams {
        ThresholdParams {
            quorum: ThresholdParam::new(self.quorum.0, self.quorum.1),
            honest: ThresholdParam::new(self.honest.0, self.honest.1),
        }
    }
    fn quorate(&self, signers: u8) -> bool {
        self.thresholds()
            .quorum
            .is_met(u64::from(signers.count_ones()), u64::from(self.n))
    }
}

pub const WORDS: usize = 6;
/// A set of messages, indexed by position in the model's message universe.
#[derive(Copy, Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct Bits(pub [u64; WORDS]);
impl Bits {
    pub fn get(&self, i: usize) -> bool {
        self.0[i / 64] >> (i % 64) & 1 == 1
    }
    pub fn set(&mut self, i: usize) {
        self.0[i / 64] |= 1 << (i % 64)
    }
    pub fn ones(&self) -> impl Iterator<Item = usize> + '_ {
        (0..WORDS).flat_map(move |w| {
            let mut x = self.0[w];
            std::iter::from_fn(move || {
                (x != 0).then(|| {
                    let b = x.trailing_zeros() as usize;
                    x &= x - 1;
                    w * 64 + b
                })
            })
        })
    }
    pub fn is_empty(&self) -> bool {
        self.0.iter().all(|w| *w == 0)
    }
}

const PROPOSAL: u32 = 1 << 28;
const VOTE: u32 = 2 << 28;
const EMITTED: u32 = 3 << 28;
const POLKA: u32 = 4 << 28;
const ENTER: u32 = 5 << 28;
const CERTIFIED: u32 = 6 << 28;
const FIRST: u32 = 7 << 28;

/// Everything in a driver that can influence a later output, in canonical form.
///
/// Included: round, step, locked, valid and decided values, the state machine's scheduled-timeout
/// flags (Malachite excludes these from `State`'s own equality, but they gate timer outputs), the
/// last prevote and precommit cast, stored proposals with validity in arrival order, received
/// votes as a set, the thresholds the vote keeper has already emitted and its cached polka
/// certificates.
///
/// Left out, with the reason:
/// * Equivocation evidence in both keepers. The driver only appends to it and hands it out.
/// * `round_certificate`, unless the model relays round certificates. The driver writes it and
///   reads it only to decide whether to rewrite it. With relay on, the consensus layer
///   publishes its votes, so the snapshot then includes it.
/// * The arrival order of votes, with one exception. The tally depends on the set, and the
///   cached polka certificate is included. The exception is a skip-round certificate, which
///   carries the first vote received from each validator for a round ahead of the driver's
///   own. When the model relays round certificates and a validator's prevote and precommit for
///   such a round are both held, the snapshot records which came first. Comparing breadth-first
///   and depth-first state counts under upstream Stateright exposed the earlier omission, and
///   `check audit` now compares every merged pair of a configuration.
/// * Commit certificates. The model never supplies one.
/// * The address, validator set, thresholds and proposer, which are fixed or follow from the round.
///
/// `tests::merged_states_agree` checks this choice: histories that share a snapshot must produce
/// equal successors and equal broadcasts under every enabled action.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Snap {
    pub round: u8,
    pub step: Step,
    /// (value, round)
    pub locked: Option<(u8, u8)>,
    pub valid: Option<(u8, u8)>,
    pub decision: Option<(u8, u8)>,
    pub scheduled: u8,
    /// Last prevote and precommit cast, as (round, value).
    pub last: [Option<(u8, u8)>; 2],
    items: Vec<u32>,
}
impl Snap {
    fn of(d: &Driver<Mc>, cfg: &Config) -> Self {
        let rs = d.round_state();
        let rv = |v: &Option<malachitebft_core_state_machine::state::RoundValue<Val>>| {
            v.as_ref().map(|x| (x.value.0, round_u8(x.round)))
        };
        let mut scheduled = 0;
        for t in Timer::ALL {
            // `check` sets the flag and reports whether it was clear. Probe a copy.
            let mut copy = rs.scheduled_timeouts;
            if !copy.check(t.kind()) {
                scheduled |= t as u8;
            }
        }
        let cast = |v: Option<&Vote>| v.map(|v| (round_u8(v.round), nil_or(&v.value)));
        let mut items = vec![];
        for (round, per) in d.proposals().all_rounds() {
            for (p, validity) in per.get_proposals_and_validities() {
                items.push(
                    PROPOSAL
                        | u32::from(round_u8(*round)) << 16
                        | u32::from(p.message.value.0) << 8
                        | ((p.message.pol_round.as_i64() + 1) as u32) << 1
                        | u32::from(validity.is_valid()),
                );
            }
        }
        for (round, per) in d.votes().all_rounds() {
            let r = u32::from(round_u8(*round)) << 16;
            let start = items.len();
            for v in per.received_votes() {
                items.push(
                    VOTE | r
                        | u32::from(v.message.typ == VoteType::Precommit) << 12
                        | u32::from(v.message.addr.0) << 8
                        | u32::from(nil_or(&v.message.value)),
                );
            }
            items[start..].sort_unstable();
            if cfg.relay_round && *round > rs.round {
                // Votes held per validator, and whether its first was a precommit.
                let mut held = [(0u8, false); 8];
                for v in per.received_votes() {
                    let h = &mut held[usize::from(v.message.addr.0)];
                    if h.0 == 0 {
                        h.1 = v.message.typ == VoteType::Precommit;
                    }
                    h.0 += 1;
                }
                for (a, h) in held.iter().enumerate().filter(|(_, h)| h.0 > 1) {
                    items.push(FIRST | r | (a as u32) << 8 | u32::from(h.1));
                }
            }
            for e in per.emitted_outputs() {
                let (kind, value) = match e {
                    Tally::PolkaAny => (0, 0),
                    Tally::PolkaNil => (1, 0),
                    Tally::PolkaValue(v) => (2, v.0),
                    Tally::PrecommitAny => (3, 0),
                    Tally::PrecommitValue(v) => (4, v.0),
                    Tally::SkipRound(to) => (5, round_u8(*to)),
                };
                items.push(EMITTED | r | kind << 8 | u32::from(value));
            }
            if let Some(c) = per.polka_certificate() {
                items.push(POLKA | r | u32::from(c.value_id.0) << 8 | u32::from(signers(c)));
            }
        }
        if let Some(c) = d.round_certificate().filter(|_| cfg.relay_round) {
            items.push(ENTER | u32::from(round_u8(c.enter_round)));
            let start = items.len();
            items.extend(certified(c).map(|m| match m {
                Msg::Vote {
                    from,
                    precommit,
                    round,
                    value,
                } => {
                    CERTIFIED
                        | u32::from(round) << 16
                        | u32::from(precommit) << 12
                        | u32::from(from) << 8
                        | u32::from(value)
                }
                _ => unreachable!(),
            }));
            items[start..].sort_unstable();
        }
        Self {
            round: round_u8(rs.round),
            step: rs.step,
            locked: rv(&rs.locked),
            valid: rv(&rs.valid),
            decision: rv(&rs.decision),
            scheduled,
            last: [cast(d.last_prevote()), cast(d.last_precommit())],
            items,
        }
    }
    /// Does the vote keeper hold a vote of this type and round from this validator?
    pub fn has_vote_from(&self, round: u8, precommit: bool, from: u8) -> bool {
        let key = VOTE | u32::from(round) << 16 | u32::from(precommit) << 12 | u32::from(from) << 8;
        self.items.iter().any(|x| x & !0xff == key)
    }
    pub fn knows_polka(&self, round: u8, value: u8) -> bool {
        let key = POLKA | u32::from(round) << 16 | u32::from(value) << 8;
        self.items.iter().any(|x| x & !0xff == key)
    }
    /// Received votes as (round, precommit, from, value).
    pub fn votes(&self) -> impl Iterator<Item = (u8, bool, u8, u8)> + '_ {
        self.items.iter().filter(|x| *x >> 28 == 2).map(|x| {
            (
                (x >> 16 & 0xff) as u8,
                x >> 12 & 1 == 1,
                (x >> 8 & 0xf) as u8,
                (x & 0xff) as u8,
            )
        })
    }
}
fn code(position: usize, timer: Timer) -> u8 {
    (position as u8) << 2 | (timer as u8).trailing_zeros() as u8
}
fn round_u8(r: Round) -> u8 {
    r.as_u32().expect("defined round") as u8
}
fn nil_or(v: &NilOrVal<Val>) -> u8 {
    match v {
        NilOrVal::Nil => NIL,
        NilOrVal::Val(v) => v.0,
    }
}
/// The votes a round certificate carries.
fn certified(c: &EnterRoundCertificate<Mc>) -> impl Iterator<Item = Msg> + '_ {
    let round = round_u8(c.certificate.round);
    c.certificate
        .round_signatures
        .iter()
        .map(move |s| Msg::Vote {
            from: s.address.0,
            precommit: s.vote_type == VoteType::Precommit,
            round,
            value: nil_or(&s.value_id),
        })
}
fn signers(c: &PolkaCertificate<Mc>) -> u8 {
    c.polka_signatures
        .iter()
        .fold(0, |m, s| m | 1 << s.address.0)
}

#[derive(Clone, Debug)]
pub struct Node {
    pub addr: u8,
    /// Rebuilds the driver. Not part of the state's identity.
    pub hist: Vec<In>,
    pub snap: Snap,
    /// Messages already handed to this validator.
    pub got: Bits,
    /// Pending timers of the current round that can still have an effect.
    pub timers: u8,
    /// A value request to the application is outstanding.
    pub want: bool,
    pub halt: Halt,
}
impl Node {
    fn identity(&self) -> (u8, &Snap, &Bits, u8, bool, Halt) {
        (
            self.addr,
            &self.snap,
            &self.got,
            self.timers,
            self.want,
            self.halt,
        )
    }
    pub fn decided(&self) -> Option<u8> {
        self.snap.decision.map(|d| d.0)
    }
}

pub struct Inner {
    /// Honest validators in address order.
    pub nodes: Vec<Node>,
    /// Messages broadcast by honest validators so far.
    pub sent: Bits,
    /// Adversary messages delivered so far.
    pub spent: u8,
    /// Timers that fired early so far. Counted only under an early-timer budget.
    pub early: u8,
    /// Turn scheduler: index of the validator whose step is next.
    pub turn: u8,
    /// Pending timers, oldest first, as `position of validator * 4 + timer index`.
    pub queue: Vec<u8>,
    pub fault: Option<String>,
    hash: u64,
}
/// Shared, with a precomputed hash. The graph stores every state twice.
#[derive(Clone)]
pub struct State(Arc<Inner>);
impl State {
    fn new(
        nodes: Vec<Node>,
        sent: Bits,
        spent: u8,
        early: u8,
        turn: u8,
        queue: Vec<u8>,
        fault: Option<String>,
    ) -> Self {
        // Fixed keys, so the value is the same in every process.
        #[allow(deprecated)]
        let mut h = std::hash::SipHasher::new();
        for n in &nodes {
            n.identity().hash(&mut h);
        }
        sent.hash(&mut h);
        (spent, early, turn, &queue).hash(&mut h);
        fault.hash(&mut h);
        Self(Arc::new(Inner {
            nodes,
            sent,
            spent,
            early,
            turn,
            queue,
            fault,
            hash: h.finish(),
        }))
    }
}
impl std::ops::Deref for State {
    type Target = Inner;
    fn deref(&self) -> &Inner {
        &self.0
    }
}
impl Hash for State {
    fn hash<H: Hasher>(&self, state: &mut H) {
        state.write_u64(self.hash)
    }
}
impl PartialEq for State {
    fn eq(&self, o: &Self) -> bool {
        Arc::ptr_eq(&self.0, &o.0)
            || self.hash == o.hash
                && self.sent == o.sent
                && (self.spent, self.early, self.turn) == (o.spent, o.early, o.turn)
                && self.queue == o.queue
                && self.fault == o.fault
                && self.nodes.len() == o.nodes.len()
                && self
                    .nodes
                    .iter()
                    .zip(&o.nodes)
                    .all(|(a, b)| a.identity() == b.identity())
    }
}
impl Eq for State {}
impl fmt::Debug for State {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let rv = |x: Option<(u8, u8)>| x.map_or("-".to_owned(), |(v, r)| format!("{v}@{r}"));
        for n in &self.nodes {
            let s = &n.snap;
            write!(
                f,
                "[v{} r{} {:?} lock={} valid={} dec={}{}] ",
                n.addr,
                s.round,
                s.step,
                rv(s.locked),
                rv(s.valid),
                rv(s.decision),
                match n.halt {
                    Halt::Exhausted => " EXHAUSTED",
                    Halt::Fault => " FAULT",
                    _ => "",
                }
            )?;
        }
        write!(
            f,
            "adversary={} early={} turn={}",
            self.spent, self.early, self.turn
        )?;
        if let Some(e) = &self.fault {
            write!(f, " fault={e}")?;
        }
        Ok(())
    }
}

/// One validator's driver together with the consensus-layer state around it.
struct Run<'a> {
    cfg: &'a Config,
    me: u8,
    d: Driver<Mc>,
    timers: u8,
    want: bool,
    halt: Halt,
    out: Vec<Msg>,
    fault: Option<String>,
    /// Test hook: keep feeding the driver after it has halted.
    force: bool,
}
impl<'a> Run<'a> {
    fn start(cfg: &'a Config, me: u8) -> Self {
        let d = Driver::new(
            Mc,
            HEIGHT,
            Validators::equal(cfg.n),
            Addr(me),
            cfg.thresholds(),
        );
        let mut run = Self {
            cfg,
            me,
            d,
            timers: 0,
            want: false,
            halt: Halt::Running,
            out: vec![],
            fault: None,
            force: false,
        };
        run.new_round(0);
        run.settle();
        run
    }

    /// `apply_driver_input` for `NewRound`: cancel all timeouts, then start the round.
    fn new_round(&mut self, round: u32) {
        self.timers = 0;
        self.want = false;
        if round > u32::from(self.cfg.max_round) {
            if self.halt == Halt::Running {
                self.halt = Halt::Exhausted;
            }
            return;
        }
        // A validator entering a round above 0 publishes the certificate that justifies it.
        if round > 0 && self.cfg.relay_round {
            if let Some(c) = self.d.round_certificate() {
                if c.enter_round == Round::new(round) {
                    self.out.extend(certified(c));
                }
            }
        }
        let proposer = Addr(self.cfg.proposer(round as u8));
        self.feed(Input::NewRound(HEIGHT, Round::new(round), proposer));
    }

    /// `apply_driver_input` followed by `process_driver_outputs`.
    fn feed(&mut self, input: Input<Mc>) {
        if self.halt == Halt::Fault {
            return;
        }
        let before = self.d.step();
        let outputs = match self.d.process(input) {
            Ok(o) => o,
            Err(e) => {
                self.halt = Halt::Fault;
                self.fault = Some(format!("driver error: {e:?}"));
                return;
            }
        };
        // Entering prevote cancels the propose timeout.
        if before != self.d.step() && self.d.step_is_prevote() {
            self.timers &= !(Timer::Propose as u8);
        }
        for o in outputs {
            match o {
                Output::NewRound(_, round) => self.new_round(round.as_u32().expect("round")),
                Output::Propose(p) => {
                    // A re-proposal publishes the polka certificate that justifies it.
                    if self.cfg.relay && p.pol_round.is_defined() {
                        match self.d.polka_certificate(p.pol_round, &p.value) {
                            Some(c) => self.out.push(Msg::Polka {
                                round: round_u8(p.pol_round),
                                value: p.value.0,
                                signers: signers(c),
                            }),
                            None => {
                                self.halt = Halt::Fault;
                                self.fault = Some("missing polka certificate".into());
                                return;
                            }
                        }
                    }
                    self.out.push(Msg::Proposal {
                        round: round_u8(p.round),
                        value: p.value.0,
                        pol: p.pol_round.as_i64() as i8,
                    });
                    // The proposer applies its own proposal. Its own value is valid.
                    self.feed(Input::Proposal(
                        SignedProposal::new(p, self.me),
                        Validity::Valid,
                    ));
                }
                Output::Vote(v) => {
                    self.out.push(Msg::Vote {
                        from: self.me,
                        precommit: v.typ == VoteType::Precommit,
                        round: round_u8(v.round),
                        value: nil_or(&v.value),
                    });
                    self.vote(SignedVote::new(v, self.me));
                }
                Output::Decide(..) => {
                    if self.halt == Halt::Running {
                        self.halt = Halt::Decided;
                    }
                }
                Output::ScheduleTimeout(t) => {
                    // A timeout of another round is ignored when it elapses.
                    if t.round == self.d.round() {
                        self.timers |= match t.kind {
                            TimeoutKind::Propose => Timer::Propose as u8,
                            TimeoutKind::Prevote => Timer::Prevote as u8,
                            TimeoutKind::Precommit => Timer::Precommit as u8,
                            _ => 0,
                        };
                    }
                }
                Output::GetValue(..) => {
                    if self.cfg.app_choice {
                        self.want = true;
                    } else {
                        self.value(1 + self.me % self.cfg.values);
                    }
                }
            }
        }
    }

    /// `on_vote` after its height, lookahead and signature checks: drop a vote already held.
    fn vote(&mut self, v: SignedVote<Mc>) {
        if !self.d.votes().has_vote(&v) {
            self.feed(Input::Vote(v));
        }
    }

    /// The application's value arrives. `ProposeValue` cancels the propose timeout.
    fn value(&mut self, value: u8) {
        self.want = false;
        self.timers &= !(Timer::Propose as u8);
        self.feed(Input::ProposeValue(self.d.round(), Val(value)));
    }

    /// The driver-side twin of `Tendermint::redundant`.
    fn redundant(&self, m: Msg) -> bool {
        match m {
            Msg::Vote {
                from,
                precommit,
                round,
                ..
            } => {
                let typ = if precommit {
                    VoteType::Precommit
                } else {
                    VoteType::Prevote
                };
                let round = Round::new(u32::from(round));
                (self.d.votes().per_round(round))
                    .is_some_and(|per| per.get_vote(typ, &Addr(from)).is_some())
            }
            Msg::Polka { round, value, .. } => self
                .d
                .polka_certificate(Round::new(u32::from(round)), &Val(value))
                .is_some(),
            Msg::Proposal { .. } => false,
        }
    }

    /// One input from outside the validator.
    fn ext(&mut self, x: In) {
        if self.halt != Halt::Running && !self.force {
            return;
        }
        match x {
            In::Recv(Msg::Proposal { round, value, pol }) => {
                let p = Proposal {
                    height: HEIGHT,
                    round: Round::new(u32::from(round)),
                    value: Val(value),
                    pol_round: Round::from(i64::from(pol)),
                    addr: Addr(self.cfg.proposer(round)),
                };
                let from = p.addr.0;
                // The application judges the value. Only the extra value is invalid.
                let validity = Validity::from_bool(value <= self.cfg.values);
                self.feed(Input::Proposal(SignedProposal::new(p, from), validity));
            }
            In::Recv(Msg::Vote {
                from,
                precommit,
                round,
                value,
            }) => {
                let v = Vote {
                    typ: if precommit {
                        VoteType::Precommit
                    } else {
                        VoteType::Prevote
                    },
                    height: HEIGHT,
                    round: Round::new(u32::from(round)),
                    value: if value == NIL {
                        NilOrVal::Nil
                    } else {
                        NilOrVal::Val(Val(value))
                    },
                    addr: Addr(from),
                    ext: None,
                };
                self.vote(SignedVote::new(v, from));
            }
            In::Recv(Msg::Polka {
                round,
                value,
                signers,
            }) => {
                // `on_polka_certificate`: a certificate for a polka already known is ignored.
                let r = Round::new(u32::from(round));
                if self.d.polka_certificate(r, &Val(value)).is_none() {
                    let polka_signatures = (0..self.cfg.n)
                        .filter(|i| signers >> i & 1 == 1)
                        .map(|i| PolkaSignature::new(Addr(i), i))
                        .collect();
                    self.feed(Input::PolkaCertificate(PolkaCertificate {
                        height: HEIGHT,
                        round: r,
                        value_id: Val(value),
                        polka_signatures,
                    }));
                }
            }
            In::Timeout(t) => {
                self.timers &= !(t as u8);
                self.feed(Input::TimeoutElapsed(Timeout::new(
                    self.d.round(),
                    t.kind(),
                )));
            }
            In::Value(v) => self.value(v),
        }
        self.settle();
    }

    /// Drop timers and requests that can no longer have an effect in this round.
    fn settle(&mut self) {
        if self.halt != Halt::Running {
            self.timers = 0;
            self.want = false;
            return;
        }
        let step = self.d.step();
        if step > Step::Propose {
            self.timers &= !(Timer::Propose as u8);
            self.want = false;
        }
        if step > Step::Prevote {
            self.timers &= !(Timer::Prevote as u8);
        }
    }
}

pub struct Tendermint {
    pub cfg: Config,
    universe: Vec<Msg>,
    index: HashMap<Msg, usize>,
    /// Votes and proposals the adversary may send.
    adversary: Bits,
}

impl Tendermint {
    pub fn new(cfg: Config) -> Self {
        assert!(cfg.n <= 8 && cfg.values >= 1 && cfg.max_round < 8);
        let mut universe = vec![];
        let rounds = 0..=cfg.max_round;
        for from in 0..cfg.n {
            for precommit in [false, true] {
                for round in rounds.clone() {
                    for value in 0..=cfg.all_values() {
                        universe.push(Msg::Vote {
                            from,
                            precommit,
                            round,
                            value,
                        });
                    }
                }
            }
        }
        for round in rounds.clone() {
            for value in 1..=cfg.all_values() {
                for pol in -1..round as i8 {
                    universe.push(Msg::Proposal { round, value, pol });
                }
                for signers in 1..1u16 << cfg.n {
                    if cfg.quorate(signers as u8) {
                        universe.push(Msg::Polka {
                            round,
                            value,
                            signers: signers as u8,
                        });
                    }
                }
            }
        }
        assert!(universe.len() <= WORDS * 64, "{} messages", universe.len());
        let index: HashMap<_, _> = universe.iter().enumerate().map(|(i, m)| (*m, i)).collect();
        let mut adversary = Bits::default();
        for (i, m) in universe.iter().enumerate() {
            let allowed = match *m {
                Msg::Vote {
                    from,
                    value,
                    precommit,
                    ..
                } => {
                    cfg.is_faulty(from)
                        && (value != NIL || cfg.adversary_nil)
                        && (!precommit || cfg.adversary_precommit)
                }
                Msg::Proposal { round, .. } => cfg.is_faulty(cfg.proposer(round)),
                Msg::Polka { .. } => false,
            };
            if allowed {
                adversary.set(i);
            }
        }
        Self {
            cfg,
            universe,
            index,
            adversary,
        }
    }

    pub fn id(&self, m: Msg) -> usize {
        self.index[&m]
    }

    /// The first running validator at or after position `from`, in cyclic order.
    fn next_turn(&self, nodes: &[Node], from: usize) -> u8 {
        if self.cfg.sched != Sched::Turn {
            return 0;
        }
        (0..nodes.len())
            .map(|k| (from + k) % nodes.len())
            .find(|i| nodes[*i].halt == Halt::Running)
            .unwrap_or(0) as u8
    }

    /// Honest steps enabled at one validator: deliveries, timers and value answers.
    fn honest_steps(&self, s: &State, n: &Node, quiet: &mut Option<bool>, out: &mut Vec<Action>) {
        if n.halt != Halt::Running {
            return;
        }
        let mut buf = vec![];
        self.deliverable(s, n, true, &mut buf);
        if self.cfg.sched == Sched::Unordered {
            out.extend(buf.iter().map(|m| Action::Deliver {
                to: n.addr,
                msg: *m,
            }));
        } else if !buf.is_empty() {
            out.push(Action::Drain { to: n.addr });
        }
        let no_early = self.cfg.early_budget.is_some_and(|k| s.early >= k);
        for timer in Timer::ALL {
            if n.timers & timer as u8 == 0 {
                continue;
            }
            let held = (no_early
                || self
                    .cfg
                    .timely_from
                    .is_some_and(|from| n.snap.round >= from))
                && !(*quiet.get_or_insert_with(|| self.quiescent(s)) && self.oldest(s, n, timer));
            if !held {
                out.push(Action::Timeout {
                    node: n.addr,
                    timer,
                });
            }
        }
        if n.want {
            out.extend((1..=self.cfg.values).map(|value| Action::Value {
                node: n.addr,
                value,
            }));
        }
    }

    /// Was this delivery put on the network by an honest validator?
    pub fn honest_delivery(&self, s: &State, a: &Action) -> bool {
        match a {
            Action::Deliver { msg, .. } => s.sent.get(self.id(*msg)),
            _ => true,
        }
    }

    /// Is the action an adversary message? Everything else is an honest step.
    pub fn adversarial(&self, s: &State, a: &Action) -> bool {
        matches!(a, Action::Deliver { .. }) && !self.honest_delivery(s, a)
    }

    /// Would handing `m` to this validator be a no-op in the consensus layer?
    fn redundant(&self, n: &Node, m: Msg) -> bool {
        match m {
            // A second vote of the same type and round from one validator is dropped as a
            // duplicate or kept only as equivocation evidence.
            Msg::Vote {
                from,
                precommit,
                round,
                ..
            } => n.snap.has_vote_from(round, precommit, from),
            Msg::Polka { round, value, .. } => n.snap.knows_polka(round, value),
            Msg::Proposal { .. } => false,
        }
    }

    fn deliverable(&self, s: &State, n: &Node, honest: bool, out: &mut Vec<Msg>) {
        if n.halt != Halt::Running {
            return;
        }
        let mut pool = Bits::default();
        for w in 0..WORDS {
            let src = if honest {
                s.sent.0[w]
            } else {
                self.adversary.0[w] & !s.sent.0[w]
            };
            pool.0[w] = src & !n.got.0[w];
        }
        for i in pool.ones() {
            let m = self.universe[i];
            let (Msg::Proposal { round, .. } | Msg::Vote { round, .. } | Msg::Polka { round, .. }) =
                m;
            if !honest && !self.cfg.adversary_any_round && round != n.snap.round {
                continue;
            }
            if !self.redundant(n, m) {
                out.push(m);
            }
        }
        if !honest && self.cfg.adversary_certificates {
            // A genuine certificate: honest signers did send the prevote, and at least one
            // faulty validator signs, or it would add nothing to the honest messages.
            for (i, m) in self.universe.iter().enumerate() {
                let Msg::Polka {
                    round,
                    value,
                    signers,
                } = *m
                else {
                    continue;
                };
                if n.got.get(i) || s.sent.get(i) || signers & self.cfg.faulty == 0 {
                    continue;
                }
                let genuine = (0..self.cfg.n).all(|v| {
                    signers >> v & 1 == 0
                        || self.cfg.is_faulty(v)
                        || s.sent.get(self.id(Msg::Vote {
                            from: v,
                            precommit: false,
                            round,
                            value,
                        }))
                });
                if genuine && !self.redundant(n, *m) {
                    out.push(*m);
                }
            }
        }
    }

    /// No honest message is in flight and no value request is outstanding.
    pub fn quiescent(&self, s: &State) -> bool {
        let mut buf = vec![];
        s.nodes.iter().all(|n| {
            self.deliverable(s, n, true, &mut buf);
            !n.want && buf.is_empty()
        })
    }

    /// Is this the oldest pending timer? Always true without `timer_order`.
    fn oldest(&self, s: &State, n: &Node, timer: Timer) -> bool {
        let i = s.nodes.iter().position(|m| m.addr == n.addr).expect("node");
        !self.cfg.timer_order || s.queue.first() == Some(&code(i, timer))
    }

    /// A timer that fires early, in a round at or after `from`: honest messages are in flight,
    /// a value request is outstanding, or an older timer is still pending.
    pub fn premature(&self, s: &State, a: &Action, from: u8) -> bool {
        match a {
            Action::Timeout { node, timer } => {
                let n = s.nodes.iter().find(|n| n.addr == *node).expect("node");
                n.snap.round >= from && !(self.quiescent(s) && self.oldest(s, n, *timer))
            }
            _ => false,
        }
    }

    /// Keep the timer queue in step with one validator's pending timers. A validator that
    /// changes round sets its timers afresh.
    fn requeue(&self, queue: &mut Vec<u8>, i: usize, old: Option<&Node>, new: &Node) {
        if !self.cfg.timer_order {
            return;
        }
        let kept = match old {
            Some(o) if o.snap.round == new.snap.round => o.timers & new.timers,
            _ => 0,
        };
        queue.retain(|c| usize::from(c >> 2) != i || kept & 1 << (c & 3) != 0);
        for t in Timer::ALL {
            if new.timers & t as u8 & !kept != 0 {
                queue.push(code(i, t));
            }
        }
    }

    fn node(&self, run: Run<'_>, mut hist: Vec<In>, mut got: Bits) -> Node {
        let snap = Snap::of(&run.d, &self.cfg);
        let mut node_snap = snap;
        if run.halt != Halt::Running {
            // A halted validator takes no further input. Keep only what properties read.
            hist = vec![];
            got = Bits::default();
            node_snap.items = vec![];
            node_snap.scheduled = 0;
            node_snap.last = [None, None];
        }
        Node {
            addr: run.me,
            hist,
            snap: node_snap,
            got,
            timers: run.timers,
            want: run.want,
            halt: run.halt,
        }
    }

    fn replay(&self, n: &Node) -> Run<'_> {
        let mut run = Run::start(&self.cfg, n.addr);
        for x in &n.hist {
            run.ext(*x);
        }
        run.out.clear();
        run
    }

    /// The inputs an action hands to its validator.
    fn inputs(&self, s: &State, n: &Node, a: Action) -> Vec<In> {
        match a {
            Action::Deliver { msg, .. } => vec![In::Recv(msg)],
            Action::Drain { .. } => {
                let mut pending = vec![];
                self.deliverable(s, n, true, &mut pending);
                pending.into_iter().map(In::Recv).collect()
            }
            Action::Timeout { timer, .. } => vec![In::Timeout(timer)],
            Action::Value { value, .. } => vec![In::Value(value)],
            Action::Pass { .. } => vec![],
        }
    }

    /// Test support. Replay `n`, apply the deciding action `a`, then hand the driver every
    /// message, timer and value of the model. True if the driver broadcasts nothing more and
    /// its round state does not move.
    pub fn silent_after(&self, n: &Node, a: Action, s: &State) -> bool {
        let mut run = self.replay(n);
        for (k, x) in self.inputs(s, n, a).into_iter().enumerate() {
            let skip = matches!(x, In::Recv(m) if k > 0 && run.redundant(m));
            if !skip {
                run.ext(x);
            }
        }
        if run.halt != Halt::Decided {
            return false;
        }
        run.out.clear();
        run.force = true;
        let view = |d: &Driver<Mc>| {
            let s = Snap::of(d, &self.cfg);
            (s.round, s.step, s.locked, s.valid, s.decision)
        };
        let before = view(&run.d);
        let inputs = (self.universe.iter().map(|m| In::Recv(*m)))
            .chain(Timer::ALL.map(In::Timeout))
            .chain((1..=self.cfg.all_values()).map(In::Value));
        for x in inputs {
            run.ext(x);
        }
        run.out.is_empty() && run.fault.is_none() && view(&run.d) == before
    }

    /// Apply inputs to one validator in order, skipping a message once it has become redundant
    /// or the validator has halted. Returns the new node, its broadcasts and any fault.
    pub fn step(&self, n: &Node, inputs: &[In]) -> (Node, Vec<Msg>, Option<String>) {
        let attempt = catch_unwind(AssertUnwindSafe(|| {
            let mut run = self.replay(n);
            let mut hist = n.hist.clone();
            let mut got = n.got;
            for (k, x) in inputs.iter().enumerate() {
                if let In::Recv(m) = x {
                    if run.halt != Halt::Running || (k > 0 && run.redundant(*m)) {
                        continue;
                    }
                    got.set(self.id(*m));
                }
                run.ext(*x);
                hist.push(*x);
            }
            let out = std::mem::take(&mut run.out);
            let fault = run.fault.take();
            (self.node(run, hist, got), out, fault)
        }));
        attempt.unwrap_or_else(|panic| {
            let text = panic
                .downcast_ref::<String>()
                .cloned()
                .or_else(|| panic.downcast_ref::<&str>().map(|s| (*s).to_owned()))
                .unwrap_or_else(|| "panic".into());
            let mut dead = n.clone();
            dead.halt = Halt::Fault;
            dead.hist = vec![];
            dead.timers = 0;
            dead.want = false;
            (dead, vec![], Some(format!("panic: {text}")))
        })
    }
}

impl Model for Tendermint {
    type State = State;
    type Action = Action;

    fn init_states(&self) -> Vec<State> {
        let mut sent = Bits::default();
        let mut fault = None;
        let nodes: Vec<Node> = (0..self.cfg.n)
            .filter(|v| !self.cfg.is_faulty(*v))
            .map(|v| {
                let mut run = Run::start(&self.cfg, v);
                for m in std::mem::take(&mut run.out) {
                    sent.set(self.id(m));
                }
                fault = fault.take().or(run.fault.take());
                self.node(run, vec![], Bits::default())
            })
            .collect();
        let turn = self.next_turn(&nodes, 0);
        let mut queue = vec![];
        for (i, n) in nodes.iter().enumerate() {
            self.requeue(&mut queue, i, None, n);
        }
        vec![State::new(nodes, sent, 0, 0, turn, queue, fault)]
    }

    fn actions(&self, s: &State, out: &mut Vec<Action>) {
        if s.fault.is_some() {
            return;
        }
        let mut quiet = None;
        let mut only = None;
        if self.cfg.sched == Sched::Turn {
            let n = &s.nodes[s.turn as usize];
            let before = out.len();
            self.honest_steps(s, n, &mut quiet, out);
            if out.len() > before {
                only = Some(n.addr);
            } else if n.halt == Halt::Running {
                // Yield only if another validator can step, so that passing cannot cycle.
                let mut other = vec![];
                for m in s.nodes.iter().filter(|m| m.addr != n.addr) {
                    self.honest_steps(s, m, &mut quiet, &mut other);
                }
                if !other.is_empty() {
                    out.push(Action::Pass { node: n.addr });
                    only = Some(n.addr);
                }
            }
        } else {
            for n in &s.nodes {
                self.honest_steps(s, n, &mut quiet, out);
            }
        }
        if self.cfg.adversary_budget.is_some_and(|k| s.spent >= k) {
            return;
        }
        let mut buf = vec![];
        for n in s.nodes.iter().filter(|n| only.is_none_or(|a| a == n.addr)) {
            buf.clear();
            self.deliverable(s, n, false, &mut buf);
            out.extend(buf.iter().map(|m| Action::Deliver {
                to: n.addr,
                msg: *m,
            }));
        }
    }

    fn next_state(&self, s: &State, a: Action) -> Option<State> {
        let addr = match a {
            Action::Deliver { to, .. } | Action::Drain { to } => to,
            Action::Timeout { node, .. } | Action::Value { node, .. } | Action::Pass { node } => {
                node
            }
        };
        let i = s.nodes.iter().position(|n| n.addr == addr)?;
        if let Action::Pass { .. } = a {
            let turn = self.next_turn(&s.nodes, i + 1);
            return Some(State::new(
                s.nodes.clone(),
                s.sent,
                s.spent,
                s.early,
                turn,
                s.queue.clone(),
                None,
            ));
        }
        let inputs = self.inputs(s, &s.nodes[i], a);
        let (node, out, fault) = self.step(&s.nodes[i], &inputs);
        let mut nodes = s.nodes.clone();
        let mut sent = s.sent;
        for m in out {
            sent.set(self.id(m));
        }
        let spent = s.spent + u8::from(self.adversarial(s, &a));
        let counted = self.cfg.early_budget.is_some() && self.premature(s, &a, 0);
        let mut queue = s.queue.clone();
        self.requeue(&mut queue, i, Some(&s.nodes[i]), &node);
        // An honest step hands the turn on. An adversary message leaves it where it is, unless
        // the validator whose turn it was has just halted.
        let from = if self.adversarial(s, &a) {
            s.turn as usize
        } else {
            i + 1
        };
        nodes[i] = node;
        let turn = self.next_turn(&nodes, from);
        Some(State::new(
            nodes,
            sent,
            spent,
            s.early + u8::from(counted),
            turn,
            queue,
            fault,
        ))
    }

    fn format_action(&self, a: &Action) -> String {
        match *a {
            Action::Deliver { to, msg } => {
                let val = |v: u8| {
                    if v == NIL {
                        "nil".to_owned()
                    } else {
                        v.to_string()
                    }
                };
                match msg {
                    Msg::Proposal { round, value, pol } => format!(
                        "v{to} gets proposal(r{round}, {value}, pol {pol}) from v{}",
                        self.cfg.proposer(round)
                    ),
                    Msg::Vote {
                        from,
                        precommit,
                        round,
                        value,
                    } => format!(
                        "v{to} gets {}(r{round}, {}) from v{from}",
                        if precommit { "precommit" } else { "prevote" },
                        val(value)
                    ),
                    Msg::Polka {
                        round,
                        value,
                        signers,
                    } => format!(
                        "v{to} gets polka certificate(r{round}, {value}, signers {signers:04b})"
                    ),
                }
            }
            Action::Drain { to } => format!("v{to} processes its inbox"),
            Action::Timeout { node, timer } => format!("v{node} {timer:?} timeout"),
            Action::Value { node, value } => format!("v{node} application supplies {value}"),
            Action::Pass { node } => format!("v{node} yields"),
        }
    }
}

/// Read `key=value` arguments into a configuration. `check.rs` lists the keys. `limit`, `name`,
/// `out` and `search` belong to the binaries and are skipped.
pub fn config(args: &[String]) -> Config {
    let mut c = Config::default();
    for a in args {
        let (k, v) = a
            .split_once('=')
            .unwrap_or_else(|| panic!("expected key=value: {a}"));
        let flag = || matches!(v, "1" | "true" | "yes" | "on");
        match k {
            "faulty" => c.faulty = u8::from_str_radix(v, 2).expect("bit mask"),
            "rounds" => c.max_round = v.parse().expect("round"),
            "values" => c.values = v.parse().expect("count"),
            "invalid" => c.invalid = flag(),
            "app" => c.app_choice = flag(),
            "relay" => c.relay = flag(),
            "rcert" => c.relay_round = flag(),
            "certs" => c.adversary_certificates = flag(),
            "nil" => c.adversary_nil = flag(),
            "anyround" => c.adversary_any_round = flag(),
            "precommits" => c.adversary_precommit = flag(),
            "timely" => c.timely_from = v.parse().ok(),
            "order" => c.timer_order = flag(),
            "sched" => {
                c.sched = match v {
                    "unordered" => Sched::Unordered,
                    "batch" => Sched::Batch,
                    "turn" => Sched::Turn,
                    _ => panic!("unknown scheduler {v}"),
                }
            }
            "adversary" => c.adversary_budget = v.parse().ok(),
            "early" => c.early_budget = v.parse().ok(),
            "quorum" => {
                let (a, b) = v.split_once('/').expect("a/b");
                c.quorum = (a.parse().expect("a"), b.parse().expect("b"));
            }
            "limit" | "name" | "out" | "search" => (),
            _ => panic!("unknown key {k}"),
        }
    }
    c
}

/// State predicates used by the checks.
pub mod props {
    use super::*;

    /// No two honest validators decide different values.
    pub fn agreement(s: &State) -> bool {
        let mut decided = s.nodes.iter().filter_map(Node::decided);
        decided.next().is_none_or(|v| decided.all(|w| w == v))
    }
    pub fn all_decided(s: &State) -> bool {
        s.nodes.iter().all(|n| n.decided().is_some())
    }
    pub fn some_decided(s: &State) -> bool {
        s.nodes.iter().any(|n| n.decided().is_some())
    }
    /// No honest validator decides the value its application rejects.
    pub fn valid_decisions(m: &Tendermint, s: &State) -> bool {
        s.nodes
            .iter()
            .all(|n| n.decided().is_none_or(|v| v >= 1 && v <= m.cfg.values))
    }
    pub fn no_fault(s: &State) -> bool {
        s.fault.is_none()
    }
    /// No honest validator has broadcast two different votes of one type in one round, or two
    /// different proposals in one round.
    pub fn no_honest_equivocation(m: &Tendermint, s: &State) -> bool {
        let mut votes: HashMap<(u8, bool, u8), u8> = HashMap::new();
        let mut proposals: HashMap<u8, (u8, i8)> = HashMap::new();
        s.sent.ones().all(|i| match m.universe[i] {
            // A relayed round certificate can put a faulty validator's vote on the network.
            Msg::Vote { from, .. } if m.cfg.is_faulty(from) => true,
            Msg::Vote {
                from,
                precommit,
                round,
                value,
            } => *votes.entry((from, precommit, round)).or_insert(value) == value,
            Msg::Proposal { round, value, pol } => {
                *proposals.entry(round).or_insert((value, pol)) == (value, pol)
            }
            Msg::Polka { .. } => true,
        })
    }
    /// Locked and valid rounds never decrease, a decision never changes, and rounds only grow.
    pub fn monotone(s: &State, t: &State) -> bool {
        s.nodes.iter().zip(&t.nodes).all(|(a, b)| {
            let round = |x: Option<(u8, u8)>| x.map(|x| x.1);
            round(a.snap.locked) <= round(b.snap.locked)
                && round(a.snap.valid) <= round(b.snap.valid)
                && a.snap.round <= b.snap.round
                && (a.snap.decision.is_none() || a.snap.decision == b.snap.decision)
        })
    }
    /// Highest round any honest validator has entered.
    pub fn max_round(s: &State) -> u8 {
        s.nodes.iter().map(|n| n.snap.round).max().unwrap_or(0)
    }
}
