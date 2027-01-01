#![doc = include_str!("../../docs/temporal/guide.md")]
//! Exact, deterministic temporal exploration. See docs/temporal/semantics.md.
use crate::Model;
use serde::{Deserialize, Serialize};
use std::{
    collections::HashMap,
    hash::Hash,
    sync::{
        Arc,
        atomic::{AtomicBool, Ordering},
    },
    time::Instant,
};

/// Which states admit implicit stuttering?
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq, Serialize, Deserialize)]
pub enum Mode {
    #[default]
    Terminal,
    Tlc,
}

/// An interrupted run is never a complete graph.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum Reason {
    Depth,
    States,
    Edges,
    Memory,
    Timeout,
    Cancelled,
    Boundary,
    Product,
    Unsupported(String),
    Invalid(String),
    Internal(String),
    Storage(String),
    NoFairBehavior,
}

/// Limits are inclusive. Memory is a logical storage budget excluding heap payloads.
#[derive(Clone, Default)]
pub struct Limits {
    pub depth: Option<usize>,
    pub states: Option<usize>,
    pub edges: Option<usize>,
    pub bytes: Option<usize>,
    pub deadline: Option<Instant>,
    pub cancel: Option<Arc<AtomicBool>>,
    pub product_nodes: Option<usize>,
    pub product_edges: Option<usize>,
}
impl Limits {
    fn poll(&self) -> Result<(), Reason> {
        if self
            .cancel
            .as_ref()
            .is_some_and(|c| c.load(Ordering::Relaxed))
        {
            return Err(Reason::Cancelled);
        }
        if self.deadline.is_some_and(|t| Instant::now() >= t) {
            return Err(Reason::Timeout);
        }
        Ok(())
    }
}
#[derive(Clone, Copy, Default, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub struct Stats {
    pub states: usize,
    pub edges: usize,
    pub depth: usize,
    pub logical_bytes: usize,
}
/// None is reserved for the completion edge. Index refers to the unfiltered action list.
#[derive(Debug, Serialize)]
pub struct Edge<A> {
    pub to: usize,
    pub index: Option<usize>,
    pub action: Option<A>,
}
/// Immutable, closed, densely numbered reachable graph.
pub struct Graph<'a, M: Model> {
    model: &'a M,
    mode: Mode,
    states: Vec<M::State>,
    roots: Vec<usize>,
    out: Vec<Vec<Edge<M::Action>>>,
    parent: Vec<Option<(usize, usize)>>,
    stats: Stats,
    limits: Limits,
}
impl<'a, M: Model> Graph<'a, M> {
    pub fn states(&self) -> &[M::State] {
        &self.states
    }
    pub fn initial(&self) -> &[usize] {
        &self.roots
    }
    pub fn edges(&self, id: usize) -> &[Edge<M::Action>] {
        &self.out[id]
    }
    pub fn stats(&self) -> Stats {
        self.stats
    }
    pub fn mode(&self) -> Mode {
        self.mode
    }
    pub fn terminal(&self, id: usize) -> bool {
        self.out[id].iter().all(|e| e.action.is_none())
    }
    fn charge(&mut self, n: usize) -> Result<(), Reason> {
        self.stats.logical_bytes = self
            .stats
            .logical_bytes
            .checked_add(n)
            .ok_or(Reason::Memory)?;
        if self
            .limits
            .bytes
            .is_some_and(|b| self.stats.logical_bytes > b)
        {
            return Err(Reason::Memory);
        }
        Ok(())
    }
    fn account_edge(&mut self) -> Result<(), Reason> {
        if self.limits.edges.is_some_and(|n| self.stats.edges >= n) {
            return Err(Reason::Edges);
        }
        self.charge(std::mem::size_of::<Edge<M::Action>>())?;
        self.stats.edges += 1;
        Ok(())
    }
    fn edge(&mut self, s: usize, e: Edge<M::Action>) -> Result<(), Reason> {
        self.account_edge()?;
        self.out[s].push(e);
        Ok(())
    }
}
type Row<M> = Vec<(usize, <M as Model>::Action, <M as Model>::State)>;
impl<'a, M: Model> Graph<'a, M>
where
    M::State: Clone + Hash + Eq,
    M::Action: Clone,
{
    /// Fails closed on boundary pruning, including excluded initials.
    pub fn explore(model: &'a M, mode: Mode, limits: Limits) -> Result<Self, Reason> {
        Self::build(model, mode, limits, 1, None, |slice, l| {
            Ok(vec![Self::row(model, &slice[0], l)?])
        })
    }
    fn row(model: &M, state: &M::State, l: &Limits) -> Result<Row<M>, Reason> {
        let mut actions = vec![];
        model.actions(state, &mut actions);
        let mut row = vec![];
        for (k, a) in actions.into_iter().enumerate() {
            l.poll()?;
            if let Some(t) = model.next_state(state, a.clone()) {
                if l.edges.is_some_and(|n| row.len() >= n) {
                    return Err(Reason::Edges);
                }
                row.push((k, a, t));
            }
        }
        Ok(row)
    }
    /// Parallelize transition generation within a BFS layer. Commit rows in discovery order.
    pub fn parallel(
        model: &'a M,
        mode: Mode,
        limits: Limits,
        workers: usize,
    ) -> Result<Self, Reason>
    where
        M: Sync,
        M::State: Send + Sync,
        M::Action: Send,
    {
        if workers == 0 {
            return Err(Reason::Invalid("zero workers".into()));
        }
        Self::build(model, mode, limits, 8192, None, |slice, l| {
            let chunk = slice.len().div_ceil(workers).max(64);
            if chunk >= slice.len() {
                return slice.iter().map(|s| Self::row(model, s, l)).collect();
            }
            std::thread::scope(|scope| {
                let jobs: Vec<_> = slice
                    .chunks(chunk)
                    .map(|block| {
                        scope.spawn(move || {
                            block
                                .iter()
                                .map(|s| Self::row(model, s, l))
                                .collect::<Result<Vec<_>, _>>()
                        })
                    })
                    .collect();
                let mut rows = vec![];
                for job in jobs {
                    rows.extend(
                        job.join()
                            .map_err(|_| Reason::Internal("worker panicked".into()))??,
                    )
                }
                Ok(rows)
            })
        })
    }
    fn build(
        model: &'a M,
        mode: Mode,
        limits: Limits,
        batch: usize,
        mut packed: Option<&mut compact::Rows<M::Action>>,
        expand: impl Fn(&[M::State], &Limits) -> Result<Vec<Row<M>>, Reason>,
    ) -> Result<Self, Reason> {
        let mut g = Self {
            model,
            mode,
            limits,
            states: vec![],
            roots: vec![],
            out: vec![],
            parent: vec![],
            stats: Stats::default(),
        };
        let mut ids = HashMap::with_hasher(ahash::RandomState::new());
        g.limits.poll()?;
        for s in model.init_states() {
            let i = g.intern_with(&mut ids, s, None, 0, packed.is_none())?;
            if g.roots.len() <= i {
                g.roots.push(i)
            }
        }
        if g.roots.is_empty() {
            return Err(Reason::Invalid("empty initial set".into()));
        }
        let mut depth = 0;
        let mut end = g.states.len();
        let mut i = 0;
        while i < g.states.len() {
            if i == end {
                depth += 1;
                end = g.states.len()
            }
            g.limits.poll()?;
            for row in expand(&g.states[i..end.min(i + batch)], &g.limits)? {
                let complete = mode == Mode::Tlc || row.is_empty();
                for (slot, (k, a, t)) in row.into_iter().enumerate() {
                    let to =
                        g.intern_with(&mut ids, t, Some((i, slot)), depth + 1, packed.is_none())?;
                    if let Some(rows) = packed.as_deref_mut() {
                        g.account_edge()?;
                        rows.push(to, k, a);
                    } else {
                        g.edge(
                            i,
                            Edge {
                                to,
                                index: Some(k),
                                action: Some(a),
                            },
                        )?;
                    }
                }
                if let Some(rows) = packed.as_deref_mut() {
                    rows.finish_row();
                    if complete {
                        g.account_edge()?;
                    }
                } else if complete {
                    g.edge(
                        i,
                        Edge {
                            to: i,
                            index: None,
                            action: None,
                        },
                    )?;
                }
                i += 1;
            }
        }
        g.limits.poll()?;
        Ok(g)
    }
    fn intern(
        &mut self,
        ids: &mut HashMap<M::State, usize, ahash::RandomState>,
        s: M::State,
        parent: Option<(usize, usize)>,
        d: usize,
    ) -> Result<usize, Reason> {
        self.intern_with(ids, s, parent, d, true)
    }
    fn intern_with(
        &mut self,
        ids: &mut HashMap<M::State, usize, ahash::RandomState>,
        s: M::State,
        parent: Option<(usize, usize)>,
        d: usize,
        allocate_row: bool,
    ) -> Result<usize, Reason> {
        if !self.model.within_boundary(&s) {
            return Err(Reason::Boundary);
        }
        if let Some(id) = ids.get(&s) {
            return Ok(*id);
        }
        let id = self.admit(s, parent, d, |s, id| {
            ids.insert(s.clone(), id);
        })?;
        if allocate_row {
            self.out.push(vec![]);
        }
        Ok(id)
    }

    fn admit(
        &mut self,
        s: M::State,
        parent: Option<Hop>,
        d: usize,
        remember: impl FnOnce(&M::State, usize),
    ) -> Result<usize, Reason> {
        let id = self.states.len();
        if self.limits.depth.is_some_and(|n| d > n) {
            return Err(Reason::Depth);
        }
        if self.limits.states.is_some_and(|n| id >= n) {
            return Err(Reason::States);
        }
        if id >= u32::MAX as usize - 1 {
            return Err(Reason::States);
        }
        self.charge(std::mem::size_of::<(
            M::State,
            Vec<Edge<M::Action>>,
            Option<(usize, usize)>,
        )>())?;
        remember(&s, id);
        self.states.push(s);
        self.parent.push(parent);
        self.stats.states += 1;
        self.stats.depth = self.stats.depth.max(d);
        Ok(id)
    }
}

mod compact;
pub use compact::{BfsTable, CompactGraph};
mod basic;
pub use basic::*;
mod ctl;
pub use ctl::Ctl;
mod ctl_cert;
pub use ctl_cert::{CtlCertificate, CtlEvidence, CtlProblem};
mod ctl_step;

mod fair;
// The kernel is written in the subset of Rust that Aeneas translates, so
// several style lints do not apply.
#[allow(
    clippy::collapsible_if,
    clippy::len_zero,
    clippy::needless_range_loop,
    clippy::ptr_arg,
    clippy::question_mark,
    clippy::same_item_push,
    clippy::single_match,
    clippy::too_many_arguments,
    clippy::vec_init_then_push
)]
mod kernel;
#[cfg(test)]
mod kernel_tests;
mod lower;
mod replay;
#[allow(clippy::ptr_arg)]
mod roots;
#[allow(clippy::ptr_arg)]
mod shared_step;
#[allow(clippy::ptr_arg)]
mod star_step;
pub use fair::Fairness;
mod ltl;
pub use ltl::Formula;
mod partial;
pub use partial::Partial;
mod product;
pub use product::Assuming;
mod exclude;
mod refinement;
pub use exclude::Rule;
mod violations;
pub use violations::{Coverage, Group, Step, Violations};

/// Scope is a user declaration, never inferred from Rust code.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum Scope {
    Modeled,
    Restricted(String),
    Abstraction(String),
}
/// Serializable end-to-end result, including runs that failed to build a graph.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Report {
    pub property: String,
    pub scope: Scope,
    pub mode: Mode,
    pub fairness: Vec<(String, bool)>,
    pub complete_graph: Option<Stats>,
    pub verdict: Verdict,
}
/// Explore with exact identity and verify one temporal property. Use Graph for batches.
pub fn verify<M: Model>(
    model: &M,
    mode: Mode,
    limits: Limits,
    scope: Scope,
    name: impl Into<String>,
    p: &Formula<M::State, M::Action>,
    fs: &[Fairness<M::State, M::Action>],
) -> Report
where
    M::State: Hash + Eq + Clone,
    M::Action: Clone,
{
    let (complete_graph, verdict) = match Graph::explore(model, mode, limits) {
        Ok(g) => (Some(g.stats()), g.check(p, fs)),
        Err(reason) => (None, Verdict::Inconclusive(reason)),
    };
    Report {
        property: name.into(),
        scope,
        mode,
        fairness: fs.iter().map(|f| (f.name.clone(), f.strong)).collect(),
        complete_graph,
        verdict,
    }
}
mod evidence;

#[cfg(feature = "temporal-disk")]
mod disk;
#[cfg(feature = "temporal-disk")]
pub use disk::DiskGraph;
mod dense;
mod parallel;
pub use dense::dense_eventually;
mod inclusion;
pub use inclusion::{Inclusion, TraceLanguage};
mod symmetry;
pub use symmetry::Symmetry;
mod ctl_star;
pub use ctl_star::{CtlStar, CtlStarCertificate, PathWitness};

#[cfg(feature = "temporal-lasso")]
mod lasso;
#[cfg(feature = "temporal-lasso")]
pub use lasso::{
    Backend, BackendReport, Consensus, EngineReport, LASSO_REVISION, LassoFailure, LassoOptions,
    Session, Times, WorkerInfo,
};
