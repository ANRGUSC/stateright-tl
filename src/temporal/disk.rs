//! Transactional BFS. The first unexpanded row is the queue head, and new IDs
//! form the queue tail. Only one expansion and the page cache need reside in RAM.
use super::*;
use rusqlite::{params, Connection, OptionalExtension};
use serde::de::DeserializeOwned;
use std::{collections::hash_map::DefaultHasher, hash::Hasher, path::Path};

impl From<rusqlite::Error> for Reason {
    fn from(e: rusqlite::Error) -> Self {
        Self::Storage(e.to_string())
    }
}
fn codec(e: serde_json::Error) -> Reason {
    Reason::Invalid(e.to_string())
}

/// Complete SQLite graph for exact invariants, eventualities and fair LTL.
/// Use a private local file and change revision on any change to the model,
/// action ordering, codec, architecture or Rust toolchain. See the storage guide.
pub struct DiskGraph<'a, M: Model> {
    db: Connection,
    model: &'a M,
    mode: Mode,
    limits: Limits,
    stats: Stats,
    roots: usize,
}

impl<'a, M: Model> DiskGraph<'a, M>
where
    M::State: Hash + Eq + Serialize + DeserializeOwned,
    M::Action: Clone,
{
    /// Resume a trusted checkpoint or create a new one. Interrupted batches roll back.
    pub fn explore(
        model: &'a M,
        mode: Mode,
        limits: Limits,
        path: impl AsRef<Path>,
        revision: &str,
        batch: usize,
    ) -> Result<Self, Reason> {
        limits.poll()?;
        if revision.is_empty() || batch == 0 {
            return Err(Reason::Invalid(
                "require revision and positive batch".into(),
            ));
        }
        let db = Connection::open(path)?;
        db.busy_timeout(std::time::Duration::ZERO)?;
        db.execute_batch("PRAGMA locking_mode=EXCLUSIVE; PRAGMA synchronous=FULL;
            PRAGMA temp_store=FILE; PRAGMA cache_size=-8192; PRAGMA mmap_size=0;
            BEGIN EXCLUSIVE;
            CREATE TABLE IF NOT EXISTS checkpoint(singleton INTEGER PRIMARY KEY CHECK(singleton=1), tag TEXT, head INTEGER, roots INTEGER, stats TEXT);
            CREATE TABLE IF NOT EXISTS states(id INTEGER PRIMARY KEY, bucket INTEGER, data BLOB, depth INTEGER, parent INTEGER, slot INTEGER);
            CREATE INDEX IF NOT EXISTS buckets ON states(bucket);
            CREATE TABLE IF NOT EXISTS edges(src INTEGER, slot INTEGER, dst INTEGER, action_idx INTEGER, PRIMARY KEY(src,slot)) WITHOUT ROWID;")?;
        let tag = format!("sr/1/{mode:?}/{revision}");
        let saved = db
            .query_row(
                "SELECT tag,head,roots,stats FROM checkpoint WHERE singleton=1",
                [],
                |r| {
                    Ok((
                        r.get::<_, String>(0)?,
                        r.get::<_, usize>(1)?,
                        r.get::<_, usize>(2)?,
                        r.get::<_, String>(3)?,
                    ))
                },
            )
            .optional()?;
        let mut g = Self {
            db,
            model,
            mode,
            limits,
            stats: Stats::default(),
            roots: 0,
        };
        let mut head = 0;
        if let Some((old, h, n, s)) = saved {
            head = h;
            g.roots = n;
            g.stats = serde_json::from_str(&s).map_err(codec)?;
            let integrity: String = g.db.query_row("PRAGMA quick_check", [], |r| r.get(0))?;
            let counts: (usize, usize) = g.db.query_row(
                "SELECT (SELECT count(*) FROM states),(SELECT count(*) FROM edges)",
                [],
                |r| Ok((r.get(0)?, r.get(1)?)),
            )?;
            if old != tag
                || integrity != "ok"
                || counts != (g.stats.states, g.stats.edges)
                || h > counts.0
                || n == 0
                || n > counts.0
            {
                return Err(Reason::Invalid("incompatible or damaged checkpoint".into()));
            }
            g.check_limits()?;
            g.audit_prefix(head)?;
        } else {
            for s in model.init_states() {
                g.intern(s, 0, None)?;
            }
            g.roots = g.stats.states;
            if g.roots == 0 {
                return Err(Reason::Invalid("empty initial set".into()));
            }
            g.save(&tag, 0)?;
        }
        while head < g.stats.states {
            g.limits.poll()?;
            let (s, d) = g.state(head)?;
            let mut actions = vec![];
            g.model.actions(&s, &mut actions);
            let mut slot = 0;
            for (idx, a) in actions.into_iter().enumerate() {
                g.limits.poll()?;
                if let Some(t) = model.next_state(&s, a) {
                    let to = g.intern(t, d + 1, Some((head, slot)))?;
                    g.edge(head, slot, to, Some(idx))?;
                    slot += 1;
                }
            }
            if mode == Mode::Tlc || slot == 0 {
                g.edge(head, slot, head, None)?;
            }
            head += 1;
            if head % batch == 0 {
                g.save(&tag, head)?;
            }
        }
        g.save(&tag, head)?;
        g.db.execute_batch("COMMIT")?;
        g.limits.poll()?;
        Ok(g)
    }
    fn save(&self, tag: &str, head: usize) -> Result<(), Reason> {
        self.db.execute(
            "INSERT OR REPLACE INTO checkpoint VALUES(1,?,?,?,?)",
            params![
                tag,
                head,
                self.roots,
                serde_json::to_string(&self.stats).map_err(codec)?
            ],
        )?;
        self.db.execute_batch("COMMIT; BEGIN EXCLUSIVE")?;
        Ok(())
    }
    fn check_limits(&self) -> Result<(), Reason> {
        let l = &self.limits;
        let s = self.stats;
        for (limit, used, reason) in [
            (l.states, s.states, Reason::States),
            (l.edges, s.edges, Reason::Edges),
            (l.depth, s.depth, Reason::Depth),
            (l.bytes, s.logical_bytes, Reason::Memory),
        ] {
            if limit.is_some_and(|n| used > n) {
                return Err(reason);
            }
        }
        l.poll()
    }
    fn intern(&mut self, s: M::State, d: usize, parent: Option<Hop>) -> Result<usize, Reason> {
        if !self.model.within_boundary(&s) {
            return Err(Reason::Boundary);
        }
        let mut h = DefaultHasher::new();
        s.hash(&mut h);
        let bucket = h.finish() as i64;
        let mut find = self
            .db
            .prepare_cached("SELECT id,data FROM states WHERE bucket=?")?;
        let mut rows = find.query([bucket])?;
        while let Some(r) = rows.next()? {
            self.limits.poll()?;
            if serde_json::from_slice::<M::State>(&r.get::<_, Vec<u8>>(1)?).map_err(codec)? == s {
                return Ok(r.get(0)?);
            }
        }
        let data = serde_json::to_vec(&s).map_err(codec)?;
        if serde_json::from_slice::<M::State>(&data).map_err(codec)? != s {
            return Err(Reason::Invalid("lossy state codec".into()));
        }
        let id = self.stats.states;
        self.stats.states += 1;
        self.stats.depth = self.stats.depth.max(d);
        self.stats.logical_bytes = self
            .stats
            .logical_bytes
            .checked_add(data.len() + 40)
            .ok_or(Reason::Memory)?;
        self.check_limits()?;
        self.db
            .prepare_cached("INSERT INTO states VALUES(?,?,?,?,?,?)")?
            .execute(params![
                id,
                bucket,
                data,
                d,
                parent.map(|v| v.0),
                parent.map(|v| v.1)
            ])?;
        Ok(id)
    }
    fn edge(&mut self, src: usize, k: usize, dst: usize, idx: Option<usize>) -> Result<(), Reason> {
        self.stats.edges += 1;
        self.stats.logical_bytes = self
            .stats
            .logical_bytes
            .checked_add(32)
            .ok_or(Reason::Memory)?;
        self.check_limits()?;
        self.db
            .prepare_cached("INSERT INTO edges VALUES(?,?,?,?)")?
            .execute(params![src, k, dst, idx])?;
        Ok(())
    }
    fn state(&self, id: usize) -> Result<(M::State, usize), Reason> {
        let (data, d): (Vec<u8>, usize) = self
            .db
            .prepare_cached("SELECT data,depth FROM states WHERE id=?")?
            .query_row([id], |r| Ok((r.get(0)?, r.get(1)?)))?;
        Ok((serde_json::from_slice(&data).map_err(codec)?, d))
    }
    pub fn stats(&self) -> Stats {
        self.stats
    }
    /// Target and original model action index for a trace hop.
    pub fn edge_at(&self, (s, k): Hop) -> Result<(usize, Option<usize>), Reason> {
        Ok(self
            .db
            .prepare_cached("SELECT dst,action_idx FROM edges WHERE src=? AND slot=?")?
            .query_row([s, k], |r| Ok((r.get(0)?, r.get(1)?)))?)
    }
    /// Re-enumerate every real transition and check the stored initial states,
    /// parent tree, action order and completion edges against the current model.
    /// Useful for an independent audit after restoring a trusted checkpoint.
    pub fn audit(&self) -> Result<(), Reason> {
        self.audit_prefix(self.stats.states)
    }
    fn audit_prefix(&self, head: usize) -> Result<(), Reason> {
        let invalid = || Reason::Invalid("checkpoint differs from model".into());
        let roots = self.model.init_states();
        for s in &roots {
            let mut found = false;
            for i in 0..self.roots {
                self.limits.poll()?;
                if &self.state(i)?.0 == s {
                    found = true;
                    break;
                }
            }
            if !found {
                return Err(invalid());
            }
        }
        let mut total = 0;
        for i in 0..self.stats.states {
            self.limits.poll()?;
            let (s, d) = self.state(i)?;
            if !self.model.within_boundary(&s) {
                return Err(Reason::Boundary);
            }
            if i < self.roots {
                if d != 0 || !roots.contains(&s) {
                    return Err(invalid());
                }
            } else {
                let parent: Hop = self
                    .db
                    .prepare_cached("SELECT parent,slot FROM states WHERE id=?")?
                    .query_row([i], |r| Ok((r.get(0)?, r.get(1)?)))?;
                if parent.0 >= i
                    || parent.0 >= head
                    || self.edge_at(parent)?.0 != i
                    || self.state(parent.0)?.1.checked_add(1) != Some(d)
                {
                    return Err(invalid());
                }
            }
            if i >= head {
                continue;
            }
            let mut actions = vec![];
            self.model.actions(&s, &mut actions);
            let mut k = 0;
            for (j, a) in actions.into_iter().enumerate() {
                self.limits.poll()?;
                if let Some(t) = self.model.next_state(&s, a) {
                    let (to, index) = self.edge_at((i, k))?;
                    if index != Some(j) || self.state(to)?.0 != t {
                        return Err(invalid());
                    }
                    k += 1;
                }
            }
            if self.mode == Mode::Tlc || k == 0 {
                if self.edge_at((i, k))? != (i, None) {
                    return Err(invalid());
                }
                k += 1;
            }
            total += k;
        }
        if total != self.stats.edges {
            return Err(invalid());
        }
        self.limits.poll()
    }
    /// Replay a finite path or lasso directly against the Rust transition interface.
    /// Use the same model and revision as for exploration.
    pub fn replay(&self, t: &Trace) -> Result<bool, Reason> {
        let mut i = t.start;
        if i >= self.roots || !self.model.init_states().contains(&self.state(i)?.0) {
            return Ok(false);
        }
        for (part, repeat) in [(&t.prefix, false), (&t.cycle, true)] {
            let entry = i;
            for &(s, k) in part {
                self.limits.poll()?;
                if i != s || k >= self.stats.edges {
                    return Ok(false);
                }
                let edge: Option<(usize, Option<usize>)> = self
                    .db
                    .prepare_cached("SELECT dst,action_idx FROM edges WHERE src=? AND slot=?")?
                    .query_row([s, k], |r| Ok((r.get(0)?, r.get(1)?)))
                    .optional()?;
                let Some((to, index)) = edge else {
                    return Ok(false);
                };
                let state = self.state(i)?.0;
                let mut actions = vec![];
                self.model.actions(&state, &mut actions);
                if let Some(j) = index {
                    let Some(a) = actions.get(j) else {
                        return Ok(false);
                    };
                    if self.model.next_state(&state, a.clone()) != Some(self.state(to)?.0) {
                        return Ok(false);
                    }
                } else if to != i
                    || (self.mode == Mode::Terminal
                        && actions
                            .into_iter()
                            .any(|a| self.model.next_state(&state, a).is_some()))
                {
                    return Ok(false);
                }
                i = to;
            }
            if repeat && i != entry {
                return Ok(false);
            }
        }
        Ok(true)
    }
    pub fn invariant(&self, p: impl Fn(&M::State) -> bool) -> Verdict {
        let run = || -> Result<Verdict, Reason> {
            for mut s in 0..self.stats.states {
                self.limits.poll()?;
                if p(&self.state(s)?.0) {
                    continue;
                }
                let mut prefix = vec![];
                while s >= self.roots {
                    self.limits.poll()?;
                    let hop: Hop = self.db.query_row(
                        "SELECT parent,slot FROM states WHERE id=?",
                        [s],
                        |r| Ok((r.get(0)?, r.get(1)?)),
                    )?;
                    prefix.push(hop);
                    s = hop.0;
                }
                prefix.reverse();
                return Ok(Verdict::Violated(Trace {
                    start: s,
                    prefix,
                    cycle: vec![],
                }));
            }
            self.limits.poll()?;
            Ok(Verdict::Verified)
        };
        run().unwrap_or_else(Verdict::Inconclusive)
    }
    /// Iterative three-color DFS with file-backed frames and marks. Only a
    /// returned witness needs a vector proportional to the length of a path.
    pub fn eventually(&mut self, p: impl Fn(&M::State) -> bool) -> Verdict {
        self.search(p).unwrap_or_else(Verdict::Inconclusive)
    }
    fn search(&mut self, p: impl Fn(&M::State) -> bool) -> Result<Verdict, Reason> {
        self.db.execute_batch("DROP TABLE IF EXISTS temp.mark;
            CREATE TEMP TABLE mark(id INTEGER PRIMARY KEY, active INTEGER, parent INTEGER, slot INTEGER);")?;
        let tx = self.db.unchecked_transaction()?;
        for start in 0..self.roots {
            let mut frame = Some((start, None::<usize>));
            while let Some((s, parent)) = frame {
                self.limits.poll()?;
                let mark: Option<(bool, Option<usize>, usize)> = tx
                    .prepare_cached("SELECT active,parent,slot FROM mark WHERE id=?")?
                    .query_row([s], |r| Ok((r.get(0)?, r.get(1)?, r.get(2)?)))
                    .optional()?;
                if let Some((false, _, _)) = mark {
                    break;
                }
                let (_, prev, k) = match mark {
                    None => {
                        let active = !p(&self.state(s)?.0);
                        tx.prepare_cached("INSERT INTO mark VALUES(?,?,?,0)")?
                            .execute(params![s, active, parent])?;
                        if !active {
                            frame = parent.map(|v| (v, None));
                            continue;
                        }
                        (true, parent, 0)
                    }
                    Some(m) => m,
                };
                let next: Option<usize> = tx
                    .prepare_cached("SELECT dst FROM edges WHERE src=? AND slot=?")?
                    .query_row([s, k], |r| r.get(0))
                    .optional()?;
                let Some(t) = next else {
                    if k == 0 {
                        return Err(Reason::Storage("missing row".into()));
                    }
                    tx.prepare_cached("UPDATE mark SET active=0 WHERE id=?")?
                        .execute([s])?;
                    frame = prev.map(|v| (v, None));
                    continue;
                };
                tx.prepare_cached("UPDATE mark SET slot=slot+1 WHERE id=?")?
                    .execute([s])?;
                let active: Option<bool> = tx
                    .prepare_cached("SELECT active FROM mark WHERE id=?")?
                    .query_row([t], |r| r.get(0))
                    .optional()?;
                match active {
                    None => frame = Some((t, Some(s))),
                    Some(false) => (),
                    Some(true) => {
                        let mut v = Some(s);
                        let mut prefix = vec![];
                        while let Some(i) = v {
                            self.limits.poll()?;
                            let (j, slot): (Option<usize>, usize) = tx
                                .prepare_cached("SELECT parent,slot FROM mark WHERE id=?")?
                                .query_row([i], |r| Ok((r.get(0)?, r.get(1)?)))?;
                            prefix.push((i, slot - 1));
                            v = j;
                        }
                        prefix.reverse();
                        let pos = prefix
                            .iter()
                            .position(|h| h.0 == t)
                            .ok_or_else(|| Reason::Internal("missing ancestor".into()))?;
                        let cycle = prefix.split_off(pos);
                        return Ok(Verdict::Violated(Trace {
                            start,
                            prefix,
                            cycle,
                        }));
                    }
                }
            }
        }
        self.limits.poll()?;
        Ok(Verdict::Verified)
    }
}

mod omega;
