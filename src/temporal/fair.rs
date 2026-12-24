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
        if fs.len() >= u32::MAX as usize - 1 {
            return Err(Reason::Product);
        }
        let (mut g, _) = self.valuations(&[])?;
        let goal = fs.len() as u32;
        let trigger = goal + 1;
        let classes: Vec<_> = fs
            .iter()
            .enumerate()
            .map(|(j, f)| Class {
                strong: f.1,
                enabled: j as u32,
                taken: j as u32,
            })
            .collect();
        for (i, s) in self.states.iter().enumerate() {
            self.limits.poll()?;
            g.state_bits[i].set(goal, (p.condition)(self.model, s));
            if let Some(start) = p.trigger {
                g.state_bits[i].set(trigger, start(self.model, s));
            }
            for (edge, (_, bits)) in self.out[i].iter().zip(&mut g.edges[i]) {
                if let Some(a) = &edge.action {
                    for (j, f) in fs.iter().enumerate() {
                        if (f.0)(self.model, a) {
                            bits.set(j as u32, true);
                            g.state_bits[i].set(j as u32, true);
                        }
                    }
                }
            }
        }
        let eventual = Ltl::Eventually(Box::new(Ltl::State(goal)));
        let formula = if p.trigger.is_some() {
            Ltl::Always(Box::new(Ltl::Or(vec![
                Ltl::Not(Box::new(Ltl::State(trigger))),
                eventual,
            ])))
        } else {
            eventual
        };
        let Some(lasso) = search(&self.limits, &g, &formula, &classes)? else {
            return Ok(Verdict::Verified);
        };
        let mut t = Trace {
            start: 0,
            prefix: vec![],
            cycle: vec![],
        };
        for (steps, hops) in [(&lasso.prefix, &mut t.prefix), (&lasso.cycle, &mut t.cycle)] {
            hops.extend(steps.iter().map(|&(i, k)| (i as usize, k as usize)));
        }
        t.start = t
            .prefix
            .first()
            .or(t.cycle.first())
            .ok_or_else(|| Reason::Internal("empty progress witness".into()))?
            .0;
        if !self.connected(&t) || t.cycle.is_empty() {
            return Err(Reason::Internal("invalid progress witness".into()));
        }
        let (states, steps): (Vec<_>, Vec<_>) = t
            .prefix
            .iter()
            .chain(&t.cycle)
            .map(|&(i, k)| (&g.state_bits[i], &g.edges[i][k].1))
            .unzip();
        if !tlx_live::eval_fairness(&classes, &states, &steps, t.prefix.len())
            || tlx_live::eval_lasso(&formula, &states, &steps, t.prefix.len())
        {
            return Err(Reason::Internal("invalid progress counterexample".into()));
        }
        Ok(Verdict::Violated(t))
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
            let (mut g, f) = self.valuations(fs)?;
            if search(&self.limits, &g, &Ltl::False, &f)?.is_none() {
                return Err(Reason::NoFairBehavior);
            }
            let bit = f.len() as u32;
            for (i, s) in self.states.iter().enumerate() {
                g.state_bits[i].set(bit, p(s))
            }
            let Some(l) = search(
                &self.limits,
                &g,
                &Ltl::Eventually(Box::new(Ltl::State(bit))),
                &f,
            )?
            else {
                return Ok(Verdict::Verified);
            };
            let convert = |a: Vec<(u32, u32)>| {
                a.into_iter()
                    .map(|(i, k)| (i as usize, k as usize))
                    .collect()
            };
            let start = l
                .prefix
                .first()
                .or(l.cycle.first())
                .ok_or_else(|| Reason::Internal("empty witness".into()))?
                .0 as usize;
            let t = Trace {
                start,
                prefix: convert(l.prefix),
                cycle: convert(l.cycle),
            };
            if !self.fair(&t, fs)
                || t.prefix
                    .iter()
                    .chain(&t.cycle)
                    .any(|&(s, _)| p(&self.states[s]))
            {
                return Err(Reason::Internal("invalid fair witness".into()));
            }
            Ok(Verdict::Violated(t))
        };
        run().unwrap_or_else(Verdict::Inconclusive)
    }
}

/// Every infinite suffix eventually remains in a reachable SCC. Keep full
/// enabledness (including exits), but only internal edges for each worker.
/// The original BFS tree supplies prefixes across component boundaries.
pub(super) fn acceptance(
    l: &Limits,
    g: &Live,
    classes: &[Class],
    workers: usize,
) -> Result<Option<Lasso>, Reason> {
    #[cfg(test)]
    SEARCHES.set(SEARCHES.get() + 1);
    if workers == 1 {
        return search(l, g, &Ltl::False, classes);
    }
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
    let mut jobs: Vec<Vec<usize>> = vec![];
    let mut assignment = vec![usize::MAX; n];
    let mut local = vec![0u32; n];
    let mut next = 0;
    for s in 0..n {
        l.poll()?;
        let c = labels[s];
        if !seen[s] || !g.edges[s].iter().any(|(v, _)| labels[*v as usize] == c) {
            continue;
        }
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
    let run = |ids: &[usize]| -> Result<Option<Lasso>, Reason> {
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
        let Some(w) = search(l, &sub, &Ltl::False, classes)? else {
            return Ok(None);
        };
        let lift = |(i, k): (u32, u32)| (ids[i as usize] as u32, slots[i as usize][k as usize]);
        let mut s = w
            .prefix
            .first()
            .or(w.cycle.first())
            .copied()
            .map(lift)
            .ok_or_else(|| Reason::Internal("empty SCC walk".into()))?
            .0;
        let mut prefix = vec![];
        while let Some(edge) = parent[s as usize] {
            l.poll()?;
            prefix.push(edge);
            s = edge.0;
        }
        prefix.reverse();
        prefix.extend(w.prefix.into_iter().map(lift));
        Ok(Some(Lasso {
            prefix,
            cycle: w.cycle.into_iter().map(lift).collect(),
        }))
    };
    std::thread::scope(|scope| {
        let mut handles = vec![];
        for ids in &jobs {
            let solve = &run;
            handles.push(
                std::thread::Builder::new()
                    .spawn_scoped(scope, move || solve(ids))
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
        Ok(result)
    })
}
