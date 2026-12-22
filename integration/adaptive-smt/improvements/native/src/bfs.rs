//! Depth-free explicit BFS over a Proto. The state holds no step counter, so an
//! exhausted frontier is a proof for every depth.
use crate::models::{Proto, Word};
use stateright::{Checker, Model, Property};
use std::sync::{
    atomic::{AtomicBool, Ordering::Relaxed},
    Arc,
};

#[derive(Debug, PartialEq, Clone)]
pub enum Verdict {
    /// Safe for every sequence of at most `depth` actions, or of any length if None.
    Safe {
        depth: Option<usize>,
        states: Option<usize>,
    },
    /// Actions encoded as op * choices + payload. Always replayed natively.
    Unsafe(Vec<u32>),
    Unknown(String),
}

/// Stateright offers no external stop signal: `timeout` is fixed at start,
/// `finish_when` sees discoveries only and is polled every 1,500 states. So the
/// model stops producing successors. `suppressed` records every successor list
/// or successor withheld, which is what bars such a run from reporting Safe.
#[derive(Default)]
pub struct Control {
    pub cancel: AtomicBool,
    suppressed: AtomicBool,
    bad_seen: AtomicBool,
    /// Set while Stateright replays a path. It panics if actions vanish then.
    replaying: AtomicBool,
}
impl Control {
    fn stop(&self) -> bool {
        let stop = self.cancel.load(Relaxed) && !self.replaying.load(Relaxed);
        if stop {
            self.suppressed.store(true, Relaxed);
        }
        stop
    }
}

#[derive(Clone, Debug, Hash, PartialEq, Eq)]
pub struct State<C, const N: usize> {
    pub phase: u32,
    pub data: [C; N],
}
#[derive(Clone)]
pub struct Explicit<P, const N: usize> {
    pub p: P,
    pub control: Arc<Control>,
}
impl<const N: usize, P: Proto<N>> Model for Explicit<P, N> {
    type State = State<P::C, N>;
    type Action = u32;
    fn init_states(&self) -> Vec<Self::State> {
        vec![State {
            phase: 0,
            data: self.p.init().map(P::C::num),
        }]
    }
    fn actions(&self, s: &Self::State, out: &mut Vec<u32>) {
        if self.control.stop() {
            return;
        }
        let n = self.p.choices();
        for &(op, _) in self.p.edges(s.phase) {
            out.extend((0..n).map(|i| op * n + i))
        }
    }
    fn next_state(&self, s: &Self::State, a: u32) -> Option<Self::State> {
        if self.control.stop() {
            return None;
        }
        let p = &self.p;
        let (op, i) = (a / p.choices(), a % p.choices());
        let &(_, phase) = p.edges(s.phase).iter().find(|e| e.0 == op)?;
        let data = p.step(op, P::C::num(i as u64), s.data);
        // Stateright never evaluates properties on states at target_max_depth.
        if p.bad(phase, data).into() != 0 {
            self.control.bad_seen.store(true, Relaxed);
        }
        Some(State { phase, data })
    }
    fn properties(&self) -> Vec<Property<Self>> {
        vec![Property::<Self>::always("safe", |m, s| {
            m.p.bad(s.phase, s.data).into() == 0
        })]
    }
}
pub fn model<const N: usize, P: Proto<N>>(p: &P, control: &Arc<Control>) -> Explicit<P, N> {
    Explicit {
        p: p.clone(),
        control: control.clone(),
    }
}

/// Final state after running `actions` natively, or None if one is not enabled.
pub fn replay<const N: usize, P: Proto<N>>(p: &P, actions: &[u32]) -> Option<State<P::C, N>> {
    let m = model(p, &Arc::default());
    let init = m.init_states().remove(0);
    actions.iter().try_fold(init, |s, &a| m.next_state(&s, a))
}
/// Accepts a witness only if its last state, natively computed, is bad.
pub fn witness<const N: usize, P: Proto<N>>(p: &P, actions: Vec<u32>) -> Verdict {
    match replay(p, &actions) {
        Some(s) if p.bad(s.phase, s.data).into() != 0 => Verdict::Unsafe(actions),
        _ => panic!("witness failed native replay: {actions:?}"),
    }
}

/// `depth: None` runs to a fixpoint.
pub fn bfs<const N: usize, P: Proto<N>>(
    p: &P,
    depth: Option<usize>,
    control: &Arc<Control>,
) -> Verdict {
    let run = |target: Option<usize>| {
        let b = model(p, control).checker().threads(1);
        let b = match target {
            Some(t) => b.target_max_depth(t),
            None => b,
        };
        let c = b.spawn_bfs().join();
        control.replaying.store(true, Relaxed);
        let path = c.discovery("safe").map(|p| p.into_actions());
        control.replaying.store(false, Relaxed);
        (c, path)
    };
    // The initial state has depth 1, and a state at the target depth is generated
    // but neither checked nor expanded. So D+1 generates exactly the states
    // within D actions and `bad_seen` covers the last layer.
    let target = depth.map(|d| d + 1);
    let (c, mut path) = run(target);
    if path.is_none() && control.bad_seen.load(Relaxed) {
        path = run(target.map(|t| t + 1)).1; // only to recover the path
    }
    if let Some(path) = path {
        return witness(p, path);
    }
    if control.suppressed.load(Relaxed) {
        return Verdict::Unknown("cancelled".into());
    }
    assert!(c.is_done() && !control.bad_seen.load(Relaxed));
    let fixpoint = target.is_none_or(|t| c.max_depth() < t);
    Verdict::Safe {
        depth: if fixpoint { None } else { depth },
        states: Some(c.unique_state_count()),
    }
}
