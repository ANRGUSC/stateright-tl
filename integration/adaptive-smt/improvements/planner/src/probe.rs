//! The BFS of native/src/bfs.rs with progress samples, a pause switch and a state cap.
use crate::bfs::{witness, State, Verdict};
use crate::models::{Proto, Word};
use stateright::{Checker, Model, Property};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering::Relaxed};
use std::sync::{mpsc, Arc, Condvar, Mutex, OnceLock};
use std::time::{Duration, Instant};

#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Sample {
    pub ms: f64,
    /// Distinct states found. `unique - expanded` is the queue length.
    pub unique: usize,
    /// Transitions taken.
    pub generated: usize,
    pub expanded: usize,
}
/// Everything a rule may look at while BFS runs.
#[derive(Clone, Default)]
pub struct Progress {
    pub samples: Vec<Sample>,
    /// `closed[k]` is the number of states within k actions, exact. It is known as
    /// soon as `closed[k - 1]` states have been expanded.
    pub closed: Vec<usize>,
}

#[derive(Default)]
pub struct Control {
    cancel: AtomicBool,
    paused: AtomicBool,
    gate: (Mutex<()>, Condvar),
    expanded: AtomicUsize,
    /// Successors were withheld, so this run must not report Safe.
    suppressed: AtomicBool,
    bad_seen: AtomicBool,
    /// Stateright rebuilds a witness path from the model, which must then answer in full.
    replaying: AtomicBool,
}
impl Control {
    pub fn cancel(&self) {
        self.cancel.store(true, Relaxed);
        self.pause(false);
    }
    pub fn pause(&self, on: bool) {
        let _held = self.gate.0.lock().unwrap();
        self.paused.store(on, Relaxed);
        self.gate.1.notify_all();
    }
    /// Waits while paused. Called once per expanded state.
    fn wait(&self) {
        if self.paused.load(Relaxed) && !self.replaying.load(Relaxed) {
            let held = self.gate.0.lock().unwrap();
            let on = |_: &mut ()| self.paused.load(Relaxed);
            drop(self.gate.1.wait_while(held, on).unwrap());
        }
    }
    fn stop(&self) -> bool {
        let stop = self.cancel.load(Relaxed) && !self.replaying.load(Relaxed);
        if stop {
            self.suppressed.store(true, Relaxed);
        }
        stop
    }
}

#[derive(Clone)]
struct Probed<P, const N: usize> {
    p: P,
    control: Arc<Control>,
    layers: Arc<Layers>,
}
/// Stateright's queue is first in, first out on one thread. So a layer is complete
/// exactly when as many states were expanded as had been found when it started.
struct Layers {
    closed: Mutex<Vec<usize>>,
    /// Last entry of `closed`.
    closing: AtomicUsize,
    /// Reads the running checker's count of distinct states.
    found: OnceLock<Box<dyn Fn() -> usize + Send + Sync>>,
}
impl Layers {
    fn enter(&self, expanded: usize) {
        if expanded == self.closing.load(Relaxed) {
            let found = self.found.wait()();
            self.closing.store(found, Relaxed);
            self.closed.lock().unwrap().push(found);
        }
    }
}
impl<const N: usize, P: Proto<N>> Model for Probed<P, N> {
    type State = State<P::C, N>;
    type Action = u32;
    fn init_states(&self) -> Vec<Self::State> {
        let data = self.p.init().map(P::C::num);
        vec![State { phase: 0, data }]
    }
    fn actions(&self, s: &Self::State, out: &mut Vec<u32>) {
        self.control.wait();
        if self.control.stop() {
            return;
        }
        // The only additions to the hot path, once per expanded state.
        let before = self.control.expanded.fetch_add(1, Relaxed);
        self.layers.enter(before);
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

/// Bounded BFS. `watch` sees all progress after every sample, at 0 ms and then
/// every 1 ms or 1/32 of the elapsed time, whichever is longer.
pub fn bfs<const N: usize, P: Proto<N>>(
    p: &P,
    depth: usize,
    cap: usize,
    control: &Arc<Control>,
    mut watch: impl FnMut(&Progress),
) -> Verdict {
    let start = Instant::now();
    let mut capped = false;
    let mut run = |target: usize, watching: bool| {
        control.expanded.store(0, Relaxed);
        let layers = Arc::new(Layers {
            closed: Mutex::new(vec![1]),
            closing: AtomicUsize::new(1),
            found: OnceLock::new(),
        });
        let model = Probed {
            p: p.clone(),
            control: control.clone(),
            layers: layers.clone(),
        };
        let c = model.checker().threads(1).target_max_depth(target);
        let mut c = c.spawn_bfs();
        let (send, finished) = mpsc::channel();
        let handles = c.handles();
        let c = Arc::new(c);
        let weak = Arc::downgrade(&c);
        let found = move || weak.upgrade().map_or(0, |c| c.unique_state_count());
        assert!(layers.found.set(Box::new(found)).is_ok());
        let joiner = std::thread::spawn(move || {
            for h in handles {
                h.join().expect("checker thread panicked");
            }
            let _ = send.send(());
        });
        let mut progress = Progress::default();
        progress.samples.push(Sample {
            ms: 0.0,
            unique: 1,
            generated: 0,
            expanded: 0,
        });
        loop {
            let ms = start.elapsed().as_secs_f64() * 1e3;
            // Read `expanded` first so that the queue length is never negative.
            let expanded = control.expanded.load(Relaxed);
            progress.samples.push(Sample {
                ms,
                expanded,
                unique: c.unique_state_count(),
                generated: c.state_count() - 1,
            });
            if watching {
                progress.closed.clone_from(&layers.closed.lock().unwrap());
                watch(&progress);
            }
            if c.unique_state_count() > cap {
                capped = true;
                control.cancel();
            }
            let wait = Duration::from_secs_f64((ms / 32.0).max(1.0) / 1e3);
            if finished.recv_timeout(wait) != Err(mpsc::RecvTimeoutError::Timeout) {
                break;
            }
        }
        joiner.join().expect("checker thread panicked");
        control.replaying.store(true, Relaxed);
        let path = c.discovery("safe").map(|p| p.into_actions());
        control.replaying.store(false, Relaxed);
        (path, c.max_depth(), c.unique_state_count())
    };
    // See native/src/bfs.rs: D+1 generates every state within D actions, and
    // `bad_seen` covers the last layer, which Stateright does not check itself.
    let (mut path, reached, states) = run(depth + 1, true);
    if path.is_none() && control.bad_seen.load(Relaxed) {
        path = run(depth + 2, false).0;
    }
    if let Some(path) = path {
        return witness(p, path);
    }
    if control.suppressed.load(Relaxed) || control.bad_seen.load(Relaxed) {
        let why = if capped { "state cap" } else { "cancelled" };
        return Verdict::Unknown(why.into());
    }
    Verdict::Safe {
        depth: (reached > depth).then_some(depth),
        states: Some(states),
    }
}
