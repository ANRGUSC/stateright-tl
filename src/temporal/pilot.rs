//! Experimental serial BFS. Keep the stable entry point as a separate control.
use super::*;
use hashbrown::{HashTable, hash_table::Entry};

impl<'a, M: Model> Graph<'a, M>
where
    M::State: Clone + Eq + Hash,
    M::Action: Clone,
{
    /// Pilot only. INDEX stores state IDs, REUSE recycles scratch space,
    /// TIGHT reserves exactly one row including any completion edge.
    pub fn pilot<const INDEX: bool, const REUSE: bool, const TIGHT: bool>(
        model: &'a M,
        mode: Mode,
        limits: Limits,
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
        let hash = ahash::RandomState::new();
        let mut ids = HashMap::with_hasher(hash.clone());
        let mut table = HashTable::<u32>::new();
        let mut intern = |g: &mut Self, s: M::State, parent, d| {
            if !INDEX {
                return g.intern(&mut ids, s, parent, d);
            }
            if !model.within_boundary(&s) {
                return Err(Reason::Boundary);
            }
            // Hash collisions always fall back to full state equality.
            match table.entry(
                hash.hash_one(&s),
                |&id| g.states[id as usize] == s,
                |&id| hash.hash_one(&g.states[id as usize]),
            ) {
                Entry::Occupied(e) => Ok(*e.get() as usize),
                Entry::Vacant(e) => {
                    let id = g.discover(s, parent, d, |_, _| {})?;
                    e.insert(id as u32);
                    Ok(id)
                }
            }
        };
        g.limits.poll()?;
        for s in model.init_states() {
            let id = intern(&mut g, s, None, 0)?;
            if id >= g.roots.len() {
                g.roots.push(id)
            }
        }
        if g.roots.is_empty() {
            return Err(Reason::Invalid("empty initial set".into()));
        }
        let (mut i, mut end, mut depth) = (0, g.states.len(), 0);
        let mut actions = Vec::new();
        let mut row = Vec::new();
        while i < g.states.len() {
            if i == end {
                depth += 1;
                end = g.states.len()
            }
            g.limits.poll()?;
            if REUSE {
                model.actions(&g.states[i], &mut actions);
                for (k, a) in actions.drain(..).enumerate() {
                    g.limits.poll()?;
                    if let Some(t) = model.next_state(&g.states[i], a.clone()) {
                        if g.limits.edges.is_some_and(|n| row.len() >= n) {
                            return Err(Reason::Edges);
                        }
                        row.push((k, a, t));
                    }
                }
            } else {
                row = Self::row(model, &g.states[i], &g.limits)?
            }
            let complete = mode == Mode::Tlc || row.is_empty();
            if TIGHT {
                g.out[i].reserve_exact(row.len() + usize::from(complete))
            }
            for (k, a, t) in row.drain(..) {
                let slot = g.out[i].len();
                let to = intern(&mut g, t, Some((i, slot)), depth + 1)?;
                g.edge(
                    i,
                    Edge {
                        to,
                        index: Some(k),
                        action: Some(a),
                    },
                )?;
            }
            if complete {
                g.edge(
                    i,
                    Edge {
                        to: i,
                        index: None,
                        action: None,
                    },
                )?
            }
            i += 1;
        }
        Ok(g)
    }
}
