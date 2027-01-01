//! Row-major real edges. Completion is derived from mode and row length.
use super::*;

pub(super) struct Rows<A> {
    offsets: Vec<usize>,
    // (destination, unfiltered action index). Parallel edges are distinct.
    edges: Vec<(usize, usize)>,
    actions: Actions<A>,
}

enum Actions<A> {
    Stored(Vec<A>),
    // A table's action *is* the column. No payload or callback is needed.
    Column(fn(usize) -> A),
}

fn reserved<T>(n: usize) -> Result<Vec<T>, Reason> {
    let mut v = Vec::new();
    v.try_reserve_exact(n).map_err(|_| Reason::Memory)?;
    Ok(v)
}
impl<A> Rows<A> {
    fn new(n: usize, m: usize, actions: Actions<A>) -> Result<Self, Reason> {
        let mut offsets = reserved(n.checked_add(1).ok_or(Reason::Memory)?)?;
        offsets.push(0);
        Ok(Self {
            offsets,
            edges: reserved(m)?,
            actions,
        })
    }
    pub(super) fn push(&mut self, to: usize, index: usize, action: A) {
        self.edges.push((to, index));
        if let Actions::Stored(v) = &mut self.actions {
            v.push(action)
        }
    }
    pub(super) fn finish_row(&mut self) {
        self.offsets.push(self.edges.len())
    }
}

/// Opt-in compact storage for complete graphs. Use [Self::ag_labels] for
/// state safety without fairness. [Self::into_graph] restores the ordinary
/// representation for all other queries without exploring the model again.
pub struct CompactGraph<'a, M: Model> {
    model: &'a M,
    mode: Mode,
    limits: Limits,
    states: Vec<M::State>,
    roots: Vec<usize>,
    parent: Vec<Option<Hop>>,
    stats: Stats,
    rows: Rows<M::Action>,
}
impl<'a, M: Model> CompactGraph<'a, M> {
    fn finish(g: Graph<'a, M>, rows: Rows<M::Action>) -> Self {
        debug_assert_eq!(rows.offsets.len(), g.states.len() + 1);
        Self {
            model: g.model,
            mode: g.mode,
            limits: g.limits,
            states: g.states,
            roots: g.roots,
            parent: g.parent,
            stats: g.stats,
            rows,
        }
    }

    /// Explore an ordinary model in BFS order. Capacity hints are counts
    /// of states and enabled transitions, not cutoffs. Use zero if unknown.
    pub fn explore(
        model: &'a M,
        mode: Mode,
        limits: Limits,
        state_hint: usize,
        edge_hint: usize,
    ) -> Result<Self, Reason>
    where
        M::State: Clone + Eq + Hash,
        M::Action: Clone,
    {
        limits.poll()?;
        let (n, m) = capacities::<M>(&limits, state_hint, edge_hint);
        let mut rows = Rows::new(n, m, Actions::Stored(reserved(m)?))?;
        let g = Graph::build(model, mode, limits, 1, Some(&mut rows), |slice, l| {
            Ok(vec![Graph::<M>::row(model, &slice[0], l)?])
        })?;
        Ok(Self::finish(g, rows))
    }
    /// Reachable states in BFS order.
    pub fn states(&self) -> &[M::State] {
        &self.states
    }
    /// Initial state identifiers in model order.
    pub fn initial(&self) -> &[usize] {
        &self.roots
    }
    /// Same logical counts and byte charges as [Graph::explore].
    pub fn stats(&self) -> Stats {
        self.stats
    }
    /// Completion rule used by this graph.
    pub fn mode(&self) -> Mode {
        self.mode
    }
    /// Ordered real transitions as (target, unfiltered action index).
    /// Excludes implicit stutters even in TLC mode.
    pub fn transitions(&self, s: usize) -> &[(usize, usize)] {
        &self.rows.edges[self.rows.offsets[s]..self.rows.offsets[s + 1]]
    }
    /// Test a state invariant with a shortest BFS prefix on failure.
    /// Like [Graph::invariant], this does not impose fairness.
    pub fn invariant(&self, p: impl Fn(&M::State) -> bool) -> Verdict {
        for (i, s) in self.states.iter().enumerate() {
            if let Err(r) = self.limits.poll() {
                return Verdict::Inconclusive(r);
            }
            if !p(s) {
                return Verdict::Violated(super::basic::prefix(&self.parent, i));
            }
        }
        Verdict::Verified
    }

    /// Label AG p at every state. A self-loop cannot add a vertex to
    /// backwards reachability, so terminal and TLC stutters need no storage.
    /// Use [Self::into_graph] for fair paths or other temporal operators.
    pub fn ag_labels(&self, p: impl Fn(&M::State) -> bool) -> Result<Vec<bool>, Reason> {
        self.limits.poll()?;
        let n = self.states.len();
        let mut offsets = vec![0usize; n + 1];
        for s in 0..n {
            self.limits.poll()?;
            for &(to, _) in self.transitions(s) {
                offsets[to + 1] += 1;
            }
        }
        for i in 0..n {
            offsets[i + 1] += offsets[i];
        }
        let mut pred = vec![0usize; self.rows.edges.len()];
        // Fill backwards so the end cursors become row starts.
        for s in (0..n).rev() {
            self.limits.poll()?;
            for &(to, _) in self.transitions(s) {
                offsets[to + 1] -= 1;
                pred[offsets[to + 1]] = s;
            }
        }
        offsets.rotate_left(1);
        offsets[n] = pred.len();
        let mut good = reserved(n)?;
        let mut work = Vec::new();
        for (i, s) in self.states.iter().enumerate() {
            self.limits.poll()?;
            let holds = p(s);
            good.push(holds);
            if !holds {
                work.push(i)
            }
        }
        while let Some(t) = work.pop() {
            self.limits.poll()?;
            for &s in &pred[offsets[t]..offsets[t + 1]] {
                if good[s] {
                    good[s] = false;
                    work.push(s)
                }
            }
        }
        self.limits.poll()?;
        Ok(good)
    }

    /// Restore full action records and completion edges, preserving hop
    /// numbers and parent pointers. This consumes the compact storage.
    pub fn into_graph(self) -> Graph<'a, M> {
        let Rows {
            offsets,
            edges,
            actions,
        } = self.rows;
        let mut actions = match actions {
            Actions::Stored(v) => Ok(v.into_iter()),
            Actions::Column(f) => Err(f),
        };
        let mut out = Vec::with_capacity(self.states.len());
        for (s, w) in offsets.windows(2).enumerate() {
            let complete = self.mode == Mode::Tlc || w[0] == w[1];
            let mut row = Vec::with_capacity(w[1] - w[0] + usize::from(complete));
            for &(to, k) in &edges[w[0]..w[1]] {
                let a = match &mut actions {
                    Ok(it) => it.next().expect("one action per transition"),
                    Err(f) => f(k),
                };
                row.push(Edge {
                    to,
                    index: Some(k),
                    action: Some(a),
                });
            }
            if complete {
                row.push(Edge {
                    to: s,
                    index: None,
                    action: None,
                })
            }
            out.push(row);
        }
        Graph {
            model: self.model,
            mode: self.mode,
            limits: self.limits,
            states: self.states,
            roots: self.roots,
            out,
            parent: self.parent,
            stats: self.stats,
        }
    }
}

fn capacities<M: Model>(limits: &Limits, n: usize, m: usize) -> (usize, usize) {
    let bytes = limits.bytes.unwrap_or(usize::MAX);
    (
        n.min(limits.states.unwrap_or(n))
            .min(bytes / std::mem::size_of::<Vec<Edge<M::Action>>>()),
        m.min(limits.edges.unwrap_or(m))
            .min(bytes / std::mem::size_of::<Edge<M::Action>>()),
    )
}

/// A single-root transition table. State zero is initial and action
/// identity is the column in the source row. Use [Self::import] for
/// validated BFS numbering. The input must remain available for replay.
pub struct BfsTable<'r>(pub &'r [Vec<usize>]);
impl Model for BfsTable<'_> {
    type State = usize;
    type Action = usize;
    fn init_states(&self) -> Vec<usize> {
        if self.0.is_empty() { vec![] } else { vec![0] }
    }
    fn actions(&self, s: &usize, out: &mut Vec<usize>) {
        if let Some(r) = self.0.get(*s) {
            out.extend(0..r.len())
        }
    }
    fn next_state(&self, s: &usize, a: usize) -> Option<usize> {
        self.0.get(*s)?.get(a).copied()
    }
    fn within_boundary(&self, s: &usize) -> bool {
        *s < self.0.len()
    }
}
impl BfsTable<'_> {
    /// Import a reachable table numbered by BFS discovery order. Reject
    /// skipped IDs, unreachable rows and out-of-range targets.
    pub fn import(&self, mode: Mode, limits: Limits) -> Result<CompactGraph<'_, Self>, Reason> {
        limits.poll()?;
        let n = self.0.len();
        if n == 0 {
            return Err(Reason::Invalid("empty initial set".into()));
        }
        let mut m = 0usize;
        for row in self.0 {
            limits.poll()?;
            m = m.checked_add(row.len()).ok_or(Reason::Memory)?;
        }
        let (ns, ne) = capacities::<Self>(&limits, n, m);
        let mut rows = Rows::new(ns, ne, Actions::Column(|k| k))?;
        let mut g = Graph {
            model: self,
            mode,
            limits,
            states: reserved(ns)?,
            roots: vec![0],
            out: vec![],
            parent: reserved(ns)?,
            stats: Stats::default(),
        };
        g.admit(0, None, 0, |_, _| {})?;
        let (mut depth, mut end) = (0, 1);
        for (s, row) in self.0.iter().enumerate() {
            g.limits.poll()?;
            if s >= g.states.len() {
                return Err(Reason::Invalid("unreachable table row".into()));
            }
            if s == end {
                depth += 1;
                end = g.states.len();
            }
            // Graph::row checks this before admitting successors.
            if g.limits.edges.is_some_and(|limit| row.len() > limit) {
                return Err(Reason::Edges);
            }
            for (k, &to) in row.iter().enumerate() {
                g.limits.poll()?;
                if to >= n || to > g.states.len() {
                    return Err(Reason::Invalid("invalid BFS target".into()));
                }
                if to == g.states.len() {
                    g.admit(to, Some((s, k)), depth + 1, |_, _| {})?;
                }
                g.account_edge()?;
                rows.edges.push((to, k));
            }
            if mode == Mode::Tlc || row.is_empty() {
                g.account_edge()?;
            }
            rows.finish_row();
        }
        g.limits.poll()?;
        Ok(CompactGraph::finish(g, rows))
    }
}

#[cfg(doctest)]
#[doc = include_str!("../../docs/temporal/compact.md")]
struct Guide;
