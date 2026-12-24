use super::*;
use tlx_live::{Bits, Fairness as Class, Graph as Live, Lasso, Ltl};

type Taken<S, A> = Box<dyn Fn(&S, &A, &S) -> bool>;
type Enabled<S> = Box<dyn Fn(&S) -> bool>;
/// A class of executed steps. By default enabled iff some real outgoing step matches.
pub struct Fairness<S, A> {
    pub name: String,
    pub strong: bool,
    pub(super) enabled: Option<Enabled<S>>,
    pub(super) taken: Taken<S, A>,
}
impl<S, A> Fairness<S, A> {
    pub fn weak(name: impl Into<String>, taken: impl Fn(&S, &A, &S) -> bool + 'static) -> Self {
        Self {
            name: name.into(),
            strong: false,
            enabled: None,
            taken: Box::new(taken),
        }
    }
    pub fn strong(name: impl Into<String>, taken: impl Fn(&S, &A, &S) -> bool + 'static) -> Self {
        Self {
            strong: true,
            ..Self::weak(name, taken)
        }
    }
    pub fn enabled(mut self, p: impl Fn(&S) -> bool + 'static) -> Self {
        self.enabled = Some(Box::new(p));
        self
    }
}
#[cfg(test)]
thread_local! {
    /// How often this thread has searched for an accepting run.
    pub(super) static SEARCHES: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}
pub(super) fn search(l: &Limits, g: &Live, p: &Ltl, f: &[Class]) -> Result<Option<Lasso>, Reason> {
    #[cfg(test)]
    SEARCHES.set(SEARCHES.get() + 1);
    l.poll()?;
    let result = tlx_live::check_lasso_within(g, p, f, &mut |_, _, _| l.poll().is_ok());
    l.poll()?;
    result.map(|r| r.err()).map_err(|_| Reason::Memory)
}
impl<M: Model> Graph<'_, M> {
    pub(super) fn valuations(
        &self,
        fs: &[Fairness<M::State, M::Action>],
    ) -> Result<(Live, Vec<Class>), Reason> {
        if fs.len() >= u32::MAX as usize {
            return Err(Reason::Product);
        }
        let mut g = Live {
            init: self.roots.iter().map(|&i| i as u32).collect(),
            ..Default::default()
        };
        let classes = fs
            .iter()
            .enumerate()
            .map(|(j, f)| Class {
                strong: f.strong,
                enabled: j as u32,
                taken: j as u32,
            })
            .collect();
        for (i, s) in self.states.iter().enumerate() {
            self.limits.poll()?;
            if self.out[i].len() >= u32::MAX as usize {
                return Err(Reason::Edges);
            }
            let mut en = Bits::default();
            let mut row = vec![];
            for e in &self.out[i] {
                let mut bits = Bits::default();
                if let Some(a) = &e.action {
                    for (j, f) in fs.iter().enumerate() {
                        if (f.taken)(s, a, &self.states[e.to]) {
                            bits.set(j as u32, true);
                            en.set(j as u32, true)
                        }
                    }
                }
                row.push((e.to as u32, bits))
            }
            for (j, f) in fs.iter().enumerate() {
                if let Some(explicit) = &f.enabled {
                    en.set(j as u32, explicit(s))
                }
            }
            g.state_bits.push(en);
            g.edges.push(row);
        }
        Ok((g, classes))
    }
    /// Independently evaluate WF and SF on a closed walk, without using SCC metadata.
    pub fn fair(&self, t: &Trace, fs: &[Fairness<M::State, M::Action>]) -> bool {
        self.connected(t)
            && !t.cycle.is_empty()
            && fs.iter().all(|f| {
                let taken = |i: usize, e: &Edge<M::Action>| {
                    e.action
                        .as_ref()
                        .is_some_and(|a| (f.taken)(&self.states[i], a, &self.states[e.to]))
                };
                let enabled = |&(i, _): &Hop| {
                    f.enabled.as_ref().map_or_else(
                        || self.out[i].iter().any(|e| taken(i, e)),
                        |p| p(&self.states[i]),
                    )
                };
                t.cycle.iter().any(|&(s, k)| taken(s, &self.out[s][k]))
                    || if f.strong {
                        !t.cycle.iter().any(enabled)
                    } else {
                        !t.cycle.iter().all(enabled)
                    }
            })
    }
    // Model predicates borrow the model, so evaluate them on the retained graph
    // instead of requiring 'static closures or cloning the model.
    pub(super) fn model_progress(
        &self,
        p: &crate::Property<M>,
        fs: &[crate::Fairness<M>],
    ) -> Result<Verdict, Reason> {
        use kernel::Node::*;
        let classes: Result<_, _> = fs
            .iter()
            .map(|f| self.class(f.1, |_, a, _| (f.0)(self.model, a), None))
            .collect();
        let tables = self.tables(classes?);
        let mut atoms = vec![self.state_table(|s| (p.condition)(self.model, s))?];
        // F condition, or G (trigger implies F condition).
        let mut nodes = vec![Const(true), Atom(0), Until(0, 1)];
        if let Some(start) = p.trigger {
            atoms.push(self.state_table(|s| start(self.model, s))?);
            nodes.extend([Atom(1), Not(3), Or(4, 2), Const(false), Release(6, 5)]);
        }
        let v = self.refute(&tables, &lower::formula(nodes, atoms), &lower::UNLIMITED)?;
        if let Verdict::Violated(t) = &v
            && !self.connected(t)
        {
            return Err(Reason::Internal("invalid progress witness".into()));
        }
        Ok(v)
    }
    pub fn fair_eventually(
        &self,
        p: impl Fn(&M::State) -> bool,
        fs: &[Fairness<M::State, M::Action>],
    ) -> Verdict {
        if fs.is_empty() {
            return self.eventually(p);
        }
        let run = || {
            use kernel::Node::*;
            let tables = self.fair_tables(fs)?;
            self.feasible(&tables)?;
            let atoms = vec![self.state_table(&p)?];
            let nodes = vec![Const(true), Atom(0), Until(0, 1)];
            let v = self.refute(&tables, &lower::formula(nodes, atoms), &lower::UNLIMITED)?;
            if let Verdict::Violated(t) = &v
                && (!self.fair(t, fs)
                    || t.prefix
                        .iter()
                        .chain(&t.cycle)
                        .any(|&(s, _)| p(&self.states[s])))
            {
                return Err(Reason::Internal("invalid fair witness".into()));
            }
            Ok(v)
        };
        run().unwrap_or_else(Verdict::Inconclusive)
    }
}

/// The strongly connected components that some state reaches, with the original
/// breadth first tree, which supplies prefixes across component boundaries.
struct Components {
    parent: Vec<Option<(u32, u32)>>,
    /// The least state of its component, for each state.
    labels: Vec<usize>,
    seen: Vec<bool>,
}
impl Components {
    fn new(l: &Limits, g: &Live, workers: usize) -> Result<Self, Reason> {
        let n = g.edges.len();
        let mut seen = vec![false; n];
        let mut parent = vec![None; n];
        let mut queue = vec![];
        for &s in &g.init {
            seen[s as usize] = true;
            queue.push(s as usize);
        }
        let mut i = 0;
        while i < queue.len() {
            l.poll()?;
            let s = queue[i];
            for (slot, (t, _)) in g.edges[s].iter().enumerate() {
                let to = *t as usize;
                if !seen[to] {
                    seen[to] = true;
                    parent[to] = Some((s as u32, slot as u32));
                    queue.push(to);
                }
            }
            i += 1;
        }
        drop(queue);
        let labels = super::parallel::partition(&g.edges, l, workers, &seen)?;
        Ok(Self {
            parent,
            labels,
            seen,
        })
    }
    /// A run can stay in the component of this state.
    fn cyclic(&self, g: &Live, s: usize) -> bool {
        let c = self.labels[s];
        self.seen[s]
            && g.edges[s]
                .iter()
                .any(|(v, _)| self.labels[*v as usize] == c)
    }
    /// Search the given components, which must be whole. Keep full enabledness
    /// (including exits), but only internal edges. `local` is the position in
    /// `ids`. The result starts in one of the components, not in an initial state.
    fn search(
        &self,
        l: &Limits,
        g: &Live,
        classes: &[Class],
        ids: &[usize],
        local: &[u32],
    ) -> Result<Option<Lasso>, Reason> {
        let labels = &self.labels;
        let mut sub = Live::default();
        let mut slots = Vec::with_capacity(ids.len());
        for &s in ids {
            l.poll()?;
            if labels[s] == s {
                sub.init.push(local[s]);
            }
            sub.state_bits.push(g.state_bits[s].clone());
            let mut row = vec![];
            let mut order = vec![];
            for (k, (dst, bits)) in g.edges[s].iter().enumerate() {
                let t = *dst as usize;
                if labels[t] == labels[s] {
                    row.push((local[t], bits.clone()));
                    order.push(k as u32);
                }
            }
            sub.edges.push(row);
            slots.push(order);
        }
        let lift = |(i, k): (u32, u32)| (ids[i as usize] as u32, slots[i as usize][k as usize]);
        Ok(search(l, &sub, &Ltl::False, classes)?.map(|w| Lasso {
            prefix: w.prefix.into_iter().map(lift).collect(),
            cycle: w.cycle.into_iter().map(lift).collect(),
        }))
    }
    /// Lead from an initial state to where the run starts.
    fn approach(&self, l: &Limits, w: Lasso) -> Result<Lasso, Reason> {
        let first = w.prefix.first().or(w.cycle.first());
        let mut s = first
            .ok_or_else(|| Reason::Internal("empty SCC walk".into()))?
            .0;
        let mut prefix = vec![];
        while let Some(edge) = self.parent[s as usize] {
            l.poll()?;
            prefix.push(edge);
            s = edge.0;
        }
        prefix.reverse();
        prefix.extend(w.prefix);
        Ok(Lasso {
            prefix,
            cycle: w.cycle,
        })
    }
}

/// Every infinite suffix eventually remains in a reachable SCC, so split these
/// among workers.
pub(super) fn acceptance(
    l: &Limits,
    g: &Live,
    classes: &[Class],
    workers: usize,
) -> Result<Option<Lasso>, Reason> {
    if workers == 1 {
        return search(l, g, &Ltl::False, classes);
    }
    let n = g.edges.len();
    let parts = Components::new(l, g, workers)?;
    let mut jobs: Vec<Vec<usize>> = vec![];
    let mut assignment = vec![usize::MAX; n];
    let mut local = vec![0u32; n];
    let mut next = 0;
    #[allow(clippy::needless_range_loop)]
    for s in 0..n {
        l.poll()?;
        if !parts.cyclic(g, s) {
            continue;
        }
        let c = parts.labels[s];
        if s == c {
            if next == jobs.len() {
                jobs.push(vec![]);
            }
            assignment[c] = next;
            next = (next + 1) % workers;
        }
        let job = &mut jobs[assignment[c]];
        local[s] = job.len() as u32;
        job.push(s);
    }
    let (parts, local) = (&parts, &local);
    std::thread::scope(|scope| {
        let mut handles = vec![];
        for ids in &jobs {
            handles.push(
                std::thread::Builder::new()
                    .spawn_scoped(scope, move || parts.search(l, g, classes, ids, local))
                    .map_err(|e| Reason::Internal(e.to_string()))?,
            );
        }
        let mut result = None;
        // Join in partition order, never scheduling order.
        for h in handles {
            let candidate = h
                .join()
                .map_err(|_| Reason::Internal("acceptance worker panicked".into()))??;
            result = result.or(candidate);
        }
        l.poll()?;
        result.map(|w| parts.approach(l, w)).transpose()
    })
}

/// One accepting run for each component that has any, in the order of their
/// least states. The order does not depend on scheduling.
pub(super) fn each_component(
    l: &Limits,
    g: &Live,
    classes: &[Class],
    workers: usize,
    found: &mut dyn FnMut(Lasso) -> Result<(), Reason>,
) -> Result<(), Reason> {
    let n = g.edges.len();
    let parts = Components::new(l, g, workers)?;
    // Components as slices of one array.
    let mut order: Vec<usize> = (0..n).filter(|&s| parts.cyclic(g, s)).collect();
    order.sort_by_key(|&s| parts.labels[s]);
    let jobs: Vec<&[usize]> = order
        .chunk_by(|&a, &b| parts.labels[a] == parts.labels[b])
        .collect();
    let mut local = vec![0u32; n];
    for job in &jobs {
        l.poll()?;
        for (i, &s) in job.iter().enumerate() {
            local[s] = i as u32;
        }
    }
    let next = std::sync::atomic::AtomicUsize::new(0);
    let work = || -> Result<Vec<(usize, Lasso)>, Reason> {
        let mut own = vec![];
        loop {
            let i = next.fetch_add(1, Ordering::Relaxed);
            let Some(ids) = jobs.get(i) else {
                return Ok(own);
            };
            if let Some(w) = parts.search(l, g, classes, ids, &local)? {
                own.push((i, w));
            }
        }
    };
    let mut all = std::thread::scope(|scope| {
        let mut handles = vec![];
        for _ in 1..workers.min(jobs.len()) {
            handles.push(
                std::thread::Builder::new()
                    .spawn_scoped(scope, work)
                    .map_err(|e| Reason::Internal(e.to_string()))?,
            );
        }
        let mut all = work()?;
        for h in handles {
            let own = h.join();
            all.extend(own.map_err(|_| Reason::Internal("acceptance worker panicked".into()))??);
        }
        Ok::<_, Reason>(all)
    })?;
    all.sort_unstable_by_key(|&(i, _)| i);
    for (_, w) in all {
        l.poll()?;
        found(parts.approach(l, w)?)?;
    }
    Ok(())
}
