use super::*;
use crate::{Expectation, SpecificationFor};

/// A graph-local outgoing slot, disambiguating parallel transitions.
pub type Hop = (usize, usize);
/// A finite trace has an empty cycle. Every temporal refutation has a nonempty cycle.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Trace {
    pub start: usize,
    pub prefix: Vec<Hop>,
    pub cycle: Vec<Hop>,
}
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum Verdict {
    Verified,
    Violated(Trace),
    Witness(Trace),
    Unreachable,
    Inconclusive(Reason),
}

pub(super) fn prefix(parent: &[Option<Hop>], mut i: usize) -> Trace {
    let mut prefix = vec![];
    while let Some(step) = parent[i] {
        prefix.push(step);
        i = step.0
    }
    prefix.reverse();
    Trace {
        start: i,
        prefix,
        cycle: vec![],
    }
}

impl<M: Model> Graph<'_, M> {
    pub(super) fn path(&self, i: usize) -> Trace {
        prefix(&self.parent, i)
    }
    /// Check a specification. Its fairness applies to eventuality and leads-to.
    pub fn properties(&self, spec: &SpecificationFor<'_, '_, M>) -> Vec<(&'static str, Verdict)> {
        spec.properties
            .iter()
            .map(|p| {
                let test = |s: &M::State| (p.condition)(s);
                (
                    p.name,
                    match p.expectation {
                        Expectation::Always => self.invariant(test),
                        Expectation::Sometimes => self.reach(test),
                        Expectation::Reachable => self.always_reachable(test),
                        Expectation::Eventually
                            if p.trigger.is_none() && spec.assuming.is_empty() =>
                        {
                            self.eventually(test)
                        }
                        Expectation::Eventually => self
                            .model_progress(p, spec.assuming)
                            .unwrap_or_else(Verdict::Inconclusive),
                    },
                )
            })
            .collect()
    }
    /// CTL AG EF p. A violation is a shortest path to a state with no route to p.
    pub fn always_reachable(&self, p: impl Fn(&M::State) -> bool) -> Verdict {
        let mut reverse = vec![Vec::new(); self.states.len()];
        let mut marked = vec![false; self.states.len()];
        let mut work = Vec::new();
        for (i, s) in self.states.iter().enumerate() {
            if let Err(r) = self.limits.poll() {
                return Verdict::Inconclusive(r);
            }
            if p(s) {
                marked[i] = true;
                work.push(i);
            }
            for edge in &self.out[i] {
                reverse[edge.to].push(i);
            }
        }
        while let Some(i) = work.pop() {
            if let Err(r) = self.limits.poll() {
                return Verdict::Inconclusive(r);
            }
            for &pred in &reverse[i] {
                if !marked[pred] {
                    marked[pred] = true;
                    work.push(pred);
                }
            }
        }
        match marked.iter().position(|&reaches| !reaches) {
            Some(i) => Verdict::Violated(self.path(i)),
            None => Verdict::Verified,
        }
    }
    pub fn invariant(&self, p: impl Fn(&M::State) -> bool) -> Verdict {
        match self.reach(|s| !p(s)) {
            Verdict::Witness(t) => Verdict::Violated(t),
            Verdict::Unreachable => Verdict::Verified,
            v => v,
        }
    }
    pub fn reach(&self, p: impl Fn(&M::State) -> bool) -> Verdict {
        for (i, s) in self.states.iter().enumerate() {
            if let Err(r) = self.limits.poll() {
                return Verdict::Inconclusive(r);
            }
            if p(s) {
                return Verdict::Witness(self.path(i));
            }
        }
        Verdict::Unreachable
    }
    pub fn step_invariant(&self, p: impl Fn(&M::State, &M::Action, &M::State) -> bool) -> Verdict {
        for (i, row) in self.out.iter().enumerate() {
            if let Err(r) = self.limits.poll() {
                return Verdict::Inconclusive(r);
            }
            for (k, e) in row.iter().enumerate() {
                if let Some(a) = &e.action {
                    if !p(&self.states[i], a, &self.states[e.to]) {
                        let mut t = self.path(i);
                        t.prefix.push((i, k));
                        return Verdict::Violated(t);
                    }
                }
            }
        }
        Verdict::Verified
    }
    pub fn deadlocks(&self, allowed: impl Fn(&M::State) -> bool) -> Verdict {
        for (i, s) in self.states.iter().enumerate() {
            if let Err(r) = self.limits.poll() {
                return Verdict::Inconclusive(r);
            }
            if self.terminal(i) && !allowed(s) {
                return Verdict::Violated(self.path(i));
            }
        }
        Verdict::Verified
    }
    /// Three-color DFS in the subgraph avoiding the target. Active depths locate the loop.
    pub fn eventually(&self, p: impl Fn(&M::State) -> bool) -> Verdict {
        const NEW: usize = usize::MAX;
        const DONE: usize = NEW - 1;
        let mut color: Vec<_> = self
            .states
            .iter()
            .map(|s| if p(s) { DONE } else { NEW })
            .collect();
        for &start in &self.roots {
            if color[start] != NEW {
                continue;
            }
            let mut stack = vec![(start, 0usize)];
            color[start] = 0;
            while let Some(&(v, k)) = stack.last() {
                if let Err(r) = self.limits.poll() {
                    return Verdict::Inconclusive(r);
                }
                if k == self.out[v].len() {
                    color[v] = DONE;
                    stack.pop();
                    continue;
                }
                let w = self.out[v][k].to;
                stack.last_mut().unwrap().1 += 1;
                match color[w] {
                    DONE => (),
                    NEW => {
                        color[w] = stack.len();
                        stack.push((w, 0))
                    }
                    depth => {
                        let mut prefix: Vec<_> = stack.iter().map(|&(s, i)| (s, i - 1)).collect();
                        let cycle = prefix.split_off(depth);
                        return Verdict::Violated(Trace {
                            start,
                            prefix,
                            cycle,
                        });
                    }
                }
            }
        }
        self.limits
            .poll()
            .map_or_else(Verdict::Inconclusive, |_| Verdict::Verified)
    }
}
