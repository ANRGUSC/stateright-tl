//! Construction controls for already materialized dense transition tables.
//! Hashing remains the default for every ordinary model.
use super::*;

// The unobserved key space does not contribute to the graph's logical
// storage budget, just as the temporary hash index does not.
pub(super) trait StateIds<S> {
    fn lookup(&self, state: &S, discovered: usize) -> Result<Option<usize>, Reason>;
    fn remember(&mut self, state: S, id: usize);
}

impl<S: Eq + Hash> StateIds<S> for HashMap<S, usize, ahash::RandomState> {
    fn lookup(&self, state: &S, _: usize) -> Result<Option<usize>, Reason> {
        Ok(self.get(state).copied())
    }
    fn remember(&mut self, state: S, id: usize) {
        self.insert(state, id);
    }
}

struct Dense(Vec<usize>);

impl StateIds<usize> for Dense {
    fn lookup(&self, state: &usize, _: usize) -> Result<Option<usize>, Reason> {
        let id = *self.0.get(*state).ok_or_else(invalid_target)?;
        Ok((id != usize::MAX).then_some(id))
    }
    fn remember(&mut self, state: usize, id: usize) {
        self.0[state] = id;
    }
}

// Require BFS discovery order. Exactly [0, discovered) has already been seen.
struct Ordered(usize);

impl StateIds<usize> for Ordered {
    fn lookup(&self, state: &usize, discovered: usize) -> Result<Option<usize>, Reason> {
        if *state >= self.0 {
            return Err(invalid_target());
        }
        if *state > discovered {
            return Err(Reason::Invalid("table is not in BFS order".into()));
        }
        Ok((*state < discovered).then_some(*state))
    }
    fn remember(&mut self, state: usize, id: usize) {
        debug_assert_eq!(state, id);
    }
}

fn invalid_target() -> Reason {
    Reason::Invalid("table target out of range".into())
}

/// Research fixture. State 0 is the sole root. Every row entry is an
/// enabled action whose identity is its column. The same immutable rows
/// supply replay, so no arbitrary model can be paired with unrelated edges.
pub struct ResearchTable<'r>(pub &'r [Vec<usize>]);

impl Model for ResearchTable<'_> {
    type State = usize;
    type Action = usize;
    fn init_states(&self) -> Vec<usize> {
        if self.0.is_empty() { vec![] } else { vec![0] }
    }
    fn actions(&self, s: &usize, out: &mut Vec<usize>) {
        out.extend(0..self.0[*s].len());
    }
    fn next_state(&self, s: &usize, action: usize) -> Option<usize> {
        self.0[*s].get(action).copied()
    }
    fn within_boundary(&self, s: &usize) -> bool {
        *s < self.0.len()
    }
}

impl<'a, 'r> Graph<'a, ResearchTable<'r>> {
    /// Use ordinary BFS, transition callbacks and row allocations, replacing
    /// only the temporary hash index with a vector indexed by exact state.
    /// Dense keys need not be in BFS order. Only reachable rows are explored.
    pub fn research_dense(
        model: &'a ResearchTable<'r>,
        mode: Mode,
        limits: Limits,
    ) -> Result<Self, Reason> {
        limits.poll()?;
        let mut ids = Vec::new();
        ids.try_reserve_exact(model.0.len()).map_err(|_| Reason::Memory)?;
        ids.resize(model.0.len(), usize::MAX);
        Self::build_indexed(model, mode, limits, 1, |slice, l| {
            Ok(vec![Self::row(model, &slice[0], l)?])
        }, Dense(ids))
    }

    /// Import a complete reachable table numbered by BFS discovery order.
    /// Stream rows directly. Reject gaps, unreachable rows and invalid IDs.
    pub fn research_direct(
        model: &'a ResearchTable<'r>,
        mode: Mode,
        limits: Limits,
    ) -> Result<Self, Reason> {
        limits.poll()?;
        if model.0.is_empty() {
            return Err(Reason::Invalid("empty initial set".into()));
        }
        let mut g = Self {
            model, mode, limits,
            states: vec![],
            roots: vec![0],
            out: Outgoing::default(),
            parent: vec![],
            stats: Stats::default(),
        };
        let mut ids = Ordered(model.0.len());
        g.intern(&mut ids, 0, None, 0)?;
        let mut depth = 0;
        let mut end = 1;
        for (s, row) in model.0.iter().enumerate() {
            g.limits.poll()?;
            if s >= g.states.len() {
                return Err(Reason::Invalid("unreachable table row".into()));
            }
            if s == end {
                depth += 1;
                end = g.states.len();
            }
            #[cfg(feature = "csr-forward")]
            g.out.begin(s);
            for (k, &t) in row.iter().enumerate() {
                g.limits.poll()?;
                let to = g.intern(&mut ids, t, Some((s, k)), depth + 1)?;
                g.edge(s, Edge { to, index: Some(k), action: Some(k) })?;
            }
            if mode == Mode::Tlc || row.is_empty() {
                g.edge(s, Edge { to: s, index: None, action: None })?;
            }
        }
        g.limits.poll()?;
        Ok(g)
    }
}
