//! External-memory negated product and Streett emptiness. Every search owns a
//! temporary transaction, which is rolled back even on successful return.
use super::*;
use crate::temporal::product::Arena;

struct Store<'a> {
    db: &'a Connection,
    limits: &'a Limits,
    nodes: usize,
    arcs: usize,
}

#[derive(Clone, Copy)]
struct ArcStep {
    src: usize,
    dst: usize,
    hop: Hop,
}

impl Store<'_> {
    fn init(&self) -> Result<(), Reason> {
        self.db.execute_batch(
            "
        CREATE TEMP TABLE vertex(
            id INTEGER PRIMARY KEY, base INTEGER, obligations BLOB,
            parent INTEGER, slot INTEGER, enabled BLOB,
            live INTEGER DEFAULT 1, seen INTEGER DEFAULT 0,
            finish INTEGER, comp INTEGER, up INTEGER, cursor INTEGER, via INTEGER,
            UNIQUE(base,obligations));
        CREATE TEMP TABLE arc(
            id INTEGER PRIMARY KEY, src INTEGER, dst INTEGER, slot INTEGER, taken BLOB);
        CREATE INDEX temp.forward ON arc(src,id);
        CREATE INDEX temp.backward ON arc(dst,id);",
        )?;
        Ok(())
    }
    fn intern(&mut self, base: usize, key: &[usize], parent: Option<Hop>) -> Result<usize, Reason> {
        let bytes = serde_json::to_vec(key).map_err(codec)?;
        if let Some(id) = self
            .db
            .prepare_cached("SELECT id FROM vertex WHERE base=? AND obligations=?")?
            .query_row(params![base, &bytes], |r| r.get(0))
            .optional()?
        {
            return Ok(id);
        }
        if self
            .limits
            .product_nodes
            .is_some_and(|max| self.nodes >= max)
        {
            return Err(Reason::Product);
        }
        let id = self.nodes;
        self.db
            .prepare_cached(
                "INSERT INTO vertex(id,base,obligations,parent,slot) VALUES(?,?,?,?,?)",
            )?
            .execute(params![
                id,
                base,
                bytes,
                parent.map(|p| p.0),
                parent.map(|p| p.1)
            ])?;
        self.nodes += 1;
        Ok(id)
    }
    fn edge(&mut self, src: usize, dst: usize, slot: usize, taken: &[u8]) -> Result<(), Reason> {
        if self
            .limits
            .product_edges
            .is_some_and(|max| self.arcs >= max)
        {
            return Err(Reason::Product);
        }
        self.db
            .prepare_cached("INSERT INTO arc(src,dst,slot,taken) VALUES(?,?,?,?)")?
            .execute(params![src, dst, slot, taken])?;
        self.arcs += 1;
        Ok(())
    }
}

impl<M: Model> DiskGraph<'_, M>
where
    M::State: Hash + Eq + Serialize + DeserializeOwned,
    M::Action: Clone,
{
    /// Exact fair LTL using an external-memory reachable product and disk DFS.
    /// Product and feasibility searches each observe the configured caps.
    pub fn check(
        &self,
        p: &Formula<M::State, M::Action>,
        fs: &[Fairness<M::State, M::Action>],
    ) -> Verdict {
        let run = || {
            self.limits.poll()?;
            if !fs.is_empty() && self.accepting(&Formula::constant(false), fs)?.is_none() {
                return Err(Reason::NoFairBehavior);
            }
            let trace = self.accepting(p, fs)?;
            self.limits.poll()?;
            match trace {
                None => Ok(Verdict::Verified),
                Some(t) => Ok(Verdict::Violated(t)),
            }
        };
        run().unwrap_or_else(Verdict::Inconclusive)
    }
    fn row(&self, i: usize) -> Result<Vec<Edge<M::Action>>, Reason> {
        let mut actions = vec![];
        self.model.actions(&self.state(i)?.0, &mut actions);
        let mut query = self
            .db
            .prepare_cached("SELECT dst,action_idx FROM edges WHERE src=? ORDER BY slot")?;
        let mut rows = query.query([i])?;
        let mut result = vec![];
        while let Some(r) = rows.next()? {
            self.limits.poll()?;
            let index: Option<usize> = r.get(1)?;
            let action = match index {
                None => None,
                Some(j) => Some(
                    actions
                        .get(j)
                        .ok_or_else(|| Reason::Invalid("action order changed".into()))?
                        .clone(),
                ),
            };
            result.push(Edge {
                to: r.get(0)?,
                index,
                action,
            });
        }
        if result.is_empty() {
            return Err(Reason::Storage("missing successor row".into()));
        }
        Ok(result)
    }
    fn accepting(
        &self,
        p: &Formula<M::State, M::Action>,
        fs: &[Fairness<M::State, M::Action>],
    ) -> Result<Option<Trace>, Reason> {
        let (a, root) = Arena::negated(p)?;
        let mut strong: Vec<_> = fs.iter().map(|f| f.strong).collect();
        strong.resize(fs.len() + a.untils.len(), false);
        let tx = self.db.unchecked_transaction()?;
        let mut store = Store {
            db: &tx,
            limits: &self.limits,
            nodes: 0,
            arcs: 0,
        };
        store.init()?;
        for base in 0..self.roots {
            self.limits.poll()?;
            store.intern(base, &[root], None)?;
        }
        let mut i = 0;
        while i < store.nodes {
            self.limits.poll()?;
            let (base, key): (usize, Vec<u8>) = tx
                .prepare_cached("SELECT base,obligations FROM vertex WHERE id=?")?
                .query_row([i], |r| Ok((r.get(0)?, r.get(1)?)))?;
            let obligations: Vec<usize> = serde_json::from_slice(&key).map_err(codec)?;
            let source = self.state(base)?.0;
            let mut enabled = vec![1u8; strong.len()];
            enabled[..fs.len()].fill(0);
            for (k, e) in self.row(base)?.into_iter().enumerate() {
                let target = self.state(e.to)?.0;
                let mut taken = vec![0u8; strong.len()];
                if let Some(act) = &e.action {
                    for (j, f) in fs.iter().enumerate() {
                        taken[j] = u8::from((f.taken)(&source, act, &target));
                        enabled[j] |= taken[j];
                    }
                }
                a.expand(
                    &obligations,
                    (&source, e.action.as_ref(), &target),
                    &self.limits,
                    |next, defer| {
                        let dest = store.intern(e.to, &next, Some((i, k)))?;
                        for (j, &until) in a.untils.iter().enumerate() {
                            taken[fs.len() + j] = u8::from(!defer[until]);
                        }
                        store.edge(i, dest, k, &taken)
                    },
                )?;
            }
            for (j, f) in fs.iter().enumerate() {
                if let Some(pred) = &f.enabled {
                    enabled[j] = u8::from(pred(&source));
                }
            }
            tx.prepare_cached("UPDATE vertex SET enabled=? WHERE id=?")?
                .execute(params![enabled, i])?;
            i += 1;
        }
        let trace = store.search(&strong)?;
        tx.rollback()?;
        if let Some(t) = &trace {
            if !self.validate(t, p, fs)? {
                return Err(Reason::Internal("disk witness failed validation".into()));
            }
        }
        Ok(trace)
    }
    // Remap only the returned walk and its immediate neighbors. Keep *all*
    // original outgoing edges of every visited source for derived enabledness.
    fn validate(
        &self,
        t: &Trace,
        p: &Formula<M::State, M::Action>,
        fs: &[Fairness<M::State, M::Action>],
    ) -> Result<bool, Reason> {
        if !self.replay(t)? || t.cycle.is_empty() {
            return Ok(false);
        }
        let mut ids = HashMap::new();
        let mut states = vec![];
        let mut out = vec![];
        let mut intern = |id| -> Result<usize, Reason> {
            if let Some(&x) = ids.get(&id) {
                return Ok(x);
            }
            let x = states.len();
            states.push(self.state(id)?.0);
            ids.insert(id, x);
            Ok(x)
        };
        let mut local = t.clone();
        local.start = intern(t.start)?;
        for (s, _) in local.prefix.iter_mut().chain(&mut local.cycle) {
            let original = *s;
            *s = intern(original)?;
            if out.len() <= *s {
                out.resize_with(*s + 1, Vec::new);
            }
            if out[*s].is_empty() {
                let mut row = self.row(original)?;
                for e in &mut row {
                    e.to = intern(e.to)?;
                }
                out[*s] = row;
            }
        }
        out.resize_with(states.len(), Vec::new);
        let graph = Graph {
            model: self.model,
            mode: self.mode,
            roots: vec![local.start],
            states,
            out: out.into(),
            parent: vec![],
            limits: self.limits.clone(),
            stats: Stats::default(),
        };
        Ok(graph.fair(&local, fs) && graph.holds(&local, p) == Some(false))
    }
}

impl Store<'_> {
    // A cursor stored in the row replaces a potentially very deep RAM stack.
    // Each pass visits each live node once, advancing by indexed arc ID.
    fn dfs(
        &self,
        root: usize,
        reverse: bool,
        component: usize,
        clock: &mut usize,
        route: Option<usize>,
    ) -> Result<(), Reason> {
        let mut discover = self
            .db
            .prepare_cached("UPDATE vertex SET seen=1,up=?,cursor=0,via=? WHERE id=?")?;
        let mut next = self.db.prepare_cached(if reverse {
            "SELECT id,src,slot FROM arc WHERE dst=? AND id>? ORDER BY id LIMIT 1"
        } else {
            "SELECT id,dst,slot FROM arc WHERE src=? AND id>? ORDER BY id LIMIT 1"
        })?;
        let mut read = self
            .db
            .prepare_cached("SELECT up,cursor FROM vertex WHERE id=?")?;
        let mut seek = self
            .db
            .prepare_cached("UPDATE vertex SET cursor=? WHERE id=?")?;
        let mut visit = self
            .db
            .prepare_cached("SELECT live AND NOT seen AND (? OR comp=?) FROM vertex WHERE id=?")?;
        let mut close = self.db.prepare_cached(if reverse {
            "UPDATE vertex SET comp=? WHERE id=?"
        } else {
            "UPDATE vertex SET finish=? WHERE id=?"
        })?;
        discover.execute(params![None::<usize>, 0, root])?;
        let mut current = Some(root);
        while let Some(v) = current {
            self.limits.poll()?;
            if route == Some(v) {
                return Ok(());
            }
            let (up, cursor): (Option<usize>, usize) =
                read.query_row([v], |r| Ok((r.get(0)?, r.get(1)?)))?;
            let edge: Option<(usize, usize, usize)> = next
                .query_row([v, cursor], |r| Ok((r.get(0)?, r.get(1)?, r.get(2)?)))
                .optional()?;
            if let Some((id, w, slot)) = edge {
                seek.execute([id, v])?;
                if visit.query_row(params![route.is_none(), component, w], |r| {
                    r.get::<_, bool>(0)
                })? {
                    discover.execute([v, slot, w])?;
                    current = Some(w);
                }
            } else {
                *clock += 1;
                if route.is_none() {
                    close.execute([if reverse { component } else { *clock }, v])?;
                }
                current = up;
            }
        }
        if route.is_some() {
            return Err(Reason::Internal("disconnected SCC".into()));
        }
        Ok(())
    }
    fn components(&self) -> Result<usize, Reason> {
        self.db
            .execute("UPDATE vertex SET seen=0,comp=NULL,finish=NULL", [])?;
        let mut clock = 0;
        let mut active = self
            .db
            .prepare_cached("SELECT live AND NOT seen FROM vertex WHERE id=?")?;
        for i in 0..self.nodes {
            self.limits.poll()?;
            if active.query_row([i], |r| r.get::<_, bool>(0))? {
                self.dfs(i, false, 0, &mut clock, None)?;
            }
        }
        self.db.execute("UPDATE vertex SET seen=0", [])?;
        let mut count = 0;
        let mut root = self
            .db
            .prepare_cached("SELECT id FROM vertex WHERE finish=? AND NOT seen")?;
        for pos in (1..=clock).rev() {
            self.limits.poll()?;
            if let Some(id) = root.query_row([pos], |r| r.get::<_, usize>(0)).optional()? {
                count += 1;
                self.dfs(id, true, count, &mut 0, None)?;
            }
        }
        Ok(count)
    }
    fn search(&self, strong: &[bool]) -> Result<Option<Trace>, Reason> {
        self.db.execute_batch(
            "CREATE INDEX temp.finish_idx ON vertex(finish);
          CREATE INDEX temp.group_idx ON vertex(comp,id);",
        )?;
        loop {
            let count = self.components()?;
            let mut retry = false;
            for c in 1..=count {
                self.limits.poll()?;
                let mut taken = vec![None; strong.len()];
                let mut disabled = taken.clone();
                let mut enabled = vec![false; strong.len()];
                let mut first = None;
                {
                    // Drive the join from vertices of this component, not all arcs.
                    let mut query = self.db.prepare_cached(
                        "SELECT v.id,v.base,v.enabled,a.dst,a.slot,a.taken
                         FROM vertex v INDEXED BY group_idx CROSS JOIN arc a INDEXED BY forward
                         CROSS JOIN vertex w
                         WHERE v.comp=? AND a.src=v.id AND w.id=a.dst AND w.comp=?
                         ORDER BY v.id,a.id",
                    )?;
                    let mut rows = query.query([c, c])?;
                    while let Some(r) = rows.next()? {
                        self.limits.poll()?;
                        let edge = ArcStep {
                            src: r.get(0)?,
                            dst: r.get(3)?,
                            hop: (r.get(1)?, r.get(4)?),
                        };
                        first.get_or_insert(edge);
                        let en: Vec<u8> = r.get(2)?;
                        let bits: Vec<u8> = r.get(5)?;
                        for j in 0..strong.len() {
                            if bits[j] != 0 {
                                taken[j].get_or_insert(edge);
                            }
                            if en[j] == 0 {
                                disabled[j].get_or_insert(edge);
                            } else {
                                enabled[j] = true;
                            }
                        }
                    }
                }
                // In a cyclic SCC every vertex has an internal outgoing edge.
                let Some(first) = first else {
                    self.discard(c, None)?;
                    continue;
                };
                let mut goals = vec![first];
                let mut reject = false;
                let mut prune = None;
                for (j, &sf) in strong.iter().enumerate() {
                    if let Some(e) = taken[j] {
                        goals.push(e);
                    } else if sf {
                        if enabled[j] {
                            prune = Some(j);
                        }
                    } else if let Some(e) = disabled[j] {
                        goals.push(e);
                    } else {
                        reject = true;
                        break;
                    }
                }
                if reject {
                    self.discard(c, None)?;
                } else if prune.is_some() {
                    // No internal execution. Every accepting suffix must
                    // eventually avoid the strongly enabled sources.
                    self.discard(c, prune)?;
                    retry = true;
                } else {
                    return self.witness(c, &goals).map(Some);
                }
            }
            if !retry {
                return Ok(None);
            }
        }
    }
    fn discard(&self, c: usize, bit: Option<usize>) -> Result<(), Reason> {
        let n = self.db.execute(
            "UPDATE vertex SET live=0 WHERE comp=? AND (? OR substr(enabled,?,1)=x'01')",
            params![c, bit.is_none(), bit.unwrap_or_default() + 1],
        )?;
        if n == 0 {
            return Err(Reason::Internal("empty Streett elimination".into()));
        }
        Ok(())
    }
    fn path(&self, mut v: usize, tree: bool) -> Result<(usize, Vec<Hop>), Reason> {
        let mut steps = vec![];
        let mut read = self.db.prepare_cached(if tree {
            "SELECT base,parent,slot FROM vertex WHERE id=?"
        } else {
            "SELECT base,up,via FROM vertex WHERE id=?"
        })?;
        loop {
            self.limits.poll()?;
            let (base, prev, slot): (usize, Option<usize>, Option<usize>) =
                read.query_row([v], |r| Ok((r.get(0)?, r.get(1)?, r.get(2)?)))?;
            let Some(u) = prev else {
                steps.reverse();
                return Ok((base, steps));
            };
            let s = self
                .db
                .prepare_cached("SELECT base FROM vertex WHERE id=?")?
                .query_row([u], |r| r.get(0))?;
            steps.push((
                s,
                slot.ok_or_else(|| Reason::Internal("missing trace slot".into()))?,
            ));
            v = u;
        }
    }
    fn witness(&self, c: usize, goals: &[ArcStep]) -> Result<Trace, Reason> {
        let entry = goals[0].src;
        let (start, prefix) = self.path(entry, true)?;
        let mut cycle = vec![];
        let mut current = entry;
        for target in goals.iter().map(Some).chain([None]) {
            let to = target.map_or(entry, |e| e.src);
            if current != to {
                self.db
                    .execute("UPDATE vertex SET seen=0 WHERE comp=?", [c])?;
                self.dfs(current, false, c, &mut 0, Some(to))?;
                cycle.extend(self.path(to, false)?.1);
            }
            if let Some(e) = target {
                cycle.push(e.hop);
                current = e.dst;
            }
        }
        Ok(Trace {
            start,
            prefix,
            cycle,
        })
    }
}
