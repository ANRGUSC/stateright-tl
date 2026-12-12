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
pub(super) fn search(l: &Limits, g: &Live, p: &Ltl, f: &[Class]) -> Result<Option<Lasso>, Reason> {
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
