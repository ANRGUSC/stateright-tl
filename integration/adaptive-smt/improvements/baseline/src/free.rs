//! Depth-free wrapper around a published model, and the ways to run it.
use stateright::{Checker, HasDiscoveries, Model, Property};
use std::{fmt::Debug, hash::Hash};

#[derive(Clone, Copy, PartialEq)]
pub enum Canon {
    On,
    Broken,
}

/// A published model, whose state counts its own depth.
pub trait Base:
    Model<
        State: Clone + Debug + Hash + Eq + Send + Sync,
        Action: Copy + Debug + PartialEq + Send + Sync,
    > + Send
    + Sync
    + 'static
{
    /// Reset the depth counter. It only gates `actions`, so the published
    /// transition function runs unchanged and never reaches its limit.
    fn strip(s: &mut Self::State);
    fn ok(&self, s: &Self::State) -> bool;
    /// Are there IDs whose permutation preserves transitions and property?
    fn symmetric(&self) -> bool;
    fn canon(s: &mut Self::State, how: Canon);
}

pub struct Free<M> {
    pub inner: M,
    pub sym: Option<Canon>,
    /// False turns the property off, so that a mutant's whole graph is visited.
    pub check: bool,
}
impl<M: Base> Free<M> {
    pub fn new(inner: M, sym: Option<Canon>) -> Self {
        Self {
            inner,
            sym,
            check: true,
        }
    }
    pub fn normal(&self, mut s: M::State) -> M::State {
        M::strip(&mut s);
        if let Some(how) = self.sym {
            M::canon(&mut s, how);
        }
        s
    }
}
impl<M: Base> Model for Free<M> {
    type State = M::State;
    type Action = M::Action;
    fn init_states(&self) -> Vec<M::State> {
        let init = self.inner.init_states();
        init.into_iter().map(|s| self.normal(s)).collect()
    }
    fn actions(&self, s: &M::State, out: &mut Vec<M::Action>) {
        self.inner.actions(s, out)
    }
    fn next_state(&self, s: &M::State, a: M::Action) -> Option<M::State> {
        self.inner.next_state(s, a).map(|t| self.normal(t))
    }
    fn properties(&self) -> Vec<Property<Self>> {
        vec![Property::always("safe", |m: &Self, s| {
            !m.check || m.inner.ok(s)
        })]
    }
}

/// `target_max_depth` for "no violation within `depth` steps". The checker
/// numbers initial states 1 and drops a state numbered >= the target BEFORE
/// checking its property. A state `depth` steps away has number `depth + 1`.
pub fn target(depth: u32) -> usize {
    depth as usize + 2
}

/// Shortest violation found, or none. `limit` is a `target_max_depth`.
pub fn search<M>(m: M, limit: Option<usize>, threads: usize) -> (Option<Vec<M::Action>>, String)
where
    M: Model + Send + Sync + 'static,
    M::State: Clone + Hash + PartialEq + Send + Sync + Debug,
    M::Action: Clone + PartialEq + Debug,
{
    let name = m.properties()[0].name;
    let mut b = m
        .checker()
        .threads(threads)
        .finish_when(HasDiscoveries::AnyFailures);
    if let Some(limit) = limit {
        b = b.target_max_depth(limit);
    }
    let c = b.spawn_bfs().join();
    assert!(c.is_done());
    let counts = format!(
        "states={} transitions={}",
        c.unique_state_count(),
        c.state_count() - 1
    );
    (c.discovery(name).map(|p| p.into_actions()), counts)
}

pub fn run<M: Base>(variant: &str, m: M, depth: u32, threads: usize) -> String {
    let sym = variant.starts_with("sym-").then_some(Canon::On);
    assert!(sym.is_none() || m.symmetric());
    let (found, counts) = match variant.trim_start_matches("sym-") {
        "tagged" => search(m, None, threads),
        "bounded" => {
            // More threads can cut off states; see verify::thread_cutoff.
            assert_eq!(threads, 1, "a depth limit is exact on one thread only");
            search(Free::new(m, sym), Some(target(depth)), 1)
        }
        "fixpoint" => search(Free::new(m, sym), None, threads),
        _ => panic!("unknown variant"),
    };
    show(found, &counts)
}

/// Fixpoint of any other model with a "safe" property.
pub fn run_direct<M>(m: M) -> String
where
    M: Model<State: Clone + Debug + Hash + Eq + Send + Sync, Action: Copy + Debug + PartialEq>
        + Send
        + Sync
        + 'static,
{
    let (found, counts) = search(m, None, 1);
    show(found, &counts)
}

fn show<A: Debug>(found: Option<Vec<A>>, counts: &str) -> String {
    match found {
        None => format!("PASS {counts}"),
        Some(path) => format!("FAIL {path:?} length={} {counts}", path.len()),
    }
}
