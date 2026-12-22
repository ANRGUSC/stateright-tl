//! The same check without the enum shared by both components: the state is
//! the component itself. It still calls the extracted upstream methods, but
//! repeats the postconditions of native.rs, so verify.rs compares every
//! transition with the published `next_state`.
use super::{case_of, Component, Progress, Reno, State};
use stateright::{Model, Property};
use std::{
    collections::HashSet,
    fmt::Debug,
    hash::{Hash, Hasher},
    marker::PhantomData,
};

trait Direct: Clone + Debug + Eq + Send + Sync + 'static {
    const NAME: &'static str;
    fn init() -> Self;
    /// Take one step. Returns whether it violates the property.
    fn step(&mut self, a: u32, mutant: bool) -> bool;
    /// Hash every field and `bad` in as few words as possible, without loss.
    fn feed<H: Hasher>(&self, bad: bool, h: &mut H);
    fn wrap(self) -> Component;
}
impl Direct for Progress {
    const NAME: &'static str = "raft";
    fn init() -> Self {
        let Component::Raft(p) = first(Self::NAME) else {
            unreachable!()
        };
        p
    }
    fn step(&mut self, a: u32, mutant: bool) -> bool {
        let (matched, next_idx, paused) = (self.matched, self.next_idx, self.paused);
        let n = a as u64;
        let advanced = self.maybe_update(n);
        self.paused |= mutant && advanced;
        self.matched != matched.max(n)
            || self.next_idx != next_idx.max(n + 1)
            || advanced != (self.matched != matched)
            || self.paused != (paused && !advanced)
    }
    fn feed<H: Hasher>(&self, bad: bool, h: &mut H) {
        assert!(self.next_idx < 1 << 62);
        h.write_u64(self.matched);
        h.write_u64(self.next_idx << 2 | (self.paused as u64) << 1 | bad as u64);
    }
    fn wrap(self) -> Component {
        Component::Raft(self)
    }
}
impl Direct for Reno {
    const NAME: &'static str = "reno";
    fn init() -> Self {
        let Component::Tcp(p) = first(Self::NAME) else {
            unreachable!()
        };
        p
    }
    fn step(&mut self, a: u32, mutant: bool) -> bool {
        let old = self.clone();
        let flight = (a as usize / 2) * 1024;
        let timeout = a & 1 == 1;
        if timeout {
            self.on_rto((), flight);
            if mutant && old.in_rto_recovery {
                self.ssthresh = 0;
            }
        } else {
            self.on_loss((), flight);
        }
        self.ssthresh < 2 * self.mss
            || self.cwnd < self.mss
            || if timeout {
                self.cwnd != self.mss
                    || !self.in_rto_recovery
                    || self.in_fast_recovery
                    || (old.in_rto_recovery && self.ssthresh != old.ssthresh)
            } else {
                !self.in_fast_recovery || (old.in_fast_recovery && *self != old)
            }
    }
    fn feed<H: Hasher>(&self, bad: bool, h: &mut H) {
        let flags = (self.in_fast_recovery as u64) << 2 | (self.in_rto_recovery as u64) << 1;
        assert!(self.mss < 1 << 29 && self.rwnd < 1 << 32);
        h.write_usize(self.cwnd);
        h.write_usize(self.ssthresh);
        h.write_u64((self.rwnd as u64) << 32 | (self.mss as u64) << 3 | flags | bad as u64);
    }
    fn wrap(self) -> Component {
        Component::Tcp(self)
    }
}
fn first(name: &str) -> Component {
    case_of(name, 1, 1, false).init_states().remove(0).inner
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Flat<P> {
    inner: P,
    bad: bool,
}
impl<P: Direct> Hash for Flat<P> {
    fn hash<H: Hasher>(&self, h: &mut H) {
        self.inner.feed(self.bad, h)
    }
}
struct DirectCase<P> {
    size: u32,
    mutant: bool,
    check: bool,
    kind: PhantomData<P>,
}
impl<P: Direct> Model for DirectCase<P> {
    type State = Flat<P>;
    type Action = u32;
    fn init_states(&self) -> Vec<Flat<P>> {
        vec![Flat {
            inner: P::init(),
            bad: false,
        }]
    }
    fn actions(&self, _: &Flat<P>, out: &mut Vec<u32>) {
        out.extend(0..self.size)
    }
    fn next_state(&self, s: &Flat<P>, a: u32) -> Option<Flat<P>> {
        let mut inner = s.inner.clone();
        let bad = inner.step(a, self.mutant);
        Some(Flat { inner, bad })
    }
    fn properties(&self) -> Vec<Property<Self>> {
        vec![Property::always("safe", |m: &Self, s: &Flat<P>| {
            !m.check || !s.bad
        })]
    }
}
pub fn raft(size: u32, mutant: bool, check: bool) -> impl Flatten {
    DirectCase {
        size,
        mutant,
        check,
        kind: PhantomData::<Progress>,
    }
}
pub fn reno(size: u32, mutant: bool, check: bool) -> impl Flatten {
    DirectCase {
        size,
        mutant,
        check,
        kind: PhantomData::<Reno>,
    }
}
/// Hides the private component types from the callers.
pub trait Flatten:
    Model<State: Clone + Debug + Hash + Eq + Send + Sync, Action = u32> + Send + Sync + 'static
{
    /// Every transition out of `states` matches the published model. Returns
    /// the states in its depth-free form, as text since the type is private.
    fn compare(&self, states: Vec<Self::State>) -> HashSet<String>;
}
impl<P: Direct> Flatten for DirectCase<P> {
    fn compare(&self, states: Vec<Flat<P>>) -> HashSet<String> {
        let old = case_of(P::NAME, self.size, 1, self.mutant);
        for s in &states {
            for a in 0..self.size {
                let mut expected = old.next_state(&published(s.clone()), a).unwrap();
                expected.depth = 0;
                assert_eq!(published(self.next_state(s, a).unwrap()), expected);
            }
        }
        states
            .into_iter()
            .map(|s| format!("{:?}", published(s)))
            .collect()
    }
}
/// The published, depth-free form of a flat state.
fn published<P: Direct>(s: Flat<P>) -> State {
    State {
        depth: 0,
        inner: s.inner.wrap(),
        bad: s.bad,
    }
}
