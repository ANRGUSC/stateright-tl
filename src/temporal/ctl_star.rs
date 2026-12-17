//! CTL* by eliminating innermost path quantifiers. Each path formula uses
//! one generalized Büchi product shared by all possible starting states.
use super::{
    product::{Arena, insert},
    *,
};
use std::{ops::Not, rc::Rc};
use tlx_live::Bits;

enum Expr<S> {
    Atom(String, Box<dyn Fn(&S) -> bool>),
    Not(CtlStar<S>),
    And(CtlStar<S>, CtlStar<S>),
    Or(CtlStar<S>, CtlStar<S>),
    Next(CtlStar<S>),
    Until(CtlStar<S>, CtlStar<S>),
    Release(CtlStar<S>, CtlStar<S>),
    Exists(CtlStar<S>),
}

/// CTL* over state predicates. Bind path operators with [Self::exists]
/// or [Self::forall]. A bare path formula is rejected at the root.
/// Clones share subexpressions. Predicates must be pure.
#[doc = include_str!("../../docs/ctl-star.md")]
pub struct CtlStar<S>(Rc<Expr<S>>);
impl<S> Clone for CtlStar<S> {
    fn clone(&self) -> Self {
        Self(self.0.clone())
    }
}
impl<S> Not for CtlStar<S> {
    type Output = Self;
    fn not(self) -> Self {
        Self(Rc::new(Expr::Not(self)))
    }
}
impl<S> CtlStar<S> {
    pub fn state(name: impl Into<String>, test: impl Fn(&S) -> bool + 'static) -> Self {
        Self(Rc::new(Expr::Atom(name.into(), Box::new(test))))
    }
    pub fn constant(b: bool) -> Self {
        Self::state(b.to_string(), move |_| b)
    }
    pub fn and(self, q: Self) -> Self {
        Self(Rc::new(Expr::And(self, q)))
    }
    pub fn or(self, q: Self) -> Self {
        Self(Rc::new(Expr::Or(self, q)))
    }
    pub fn implies(self, q: Self) -> Self {
        (!self).or(q)
    }
    pub fn next(self) -> Self {
        Self(Rc::new(Expr::Next(self)))
    }
    pub fn until(self, q: Self) -> Self {
        Self(Rc::new(Expr::Until(self, q)))
    }
    pub fn release(self, q: Self) -> Self {
        Self(Rc::new(Expr::Release(self, q)))
    }
    pub fn weak_until(self, q: Self) -> Self {
        q.clone().release(self.or(q))
    }
    pub fn always(self) -> Self {
        Self::constant(false).release(self)
    }
    pub fn eventually(self) -> Self {
        Self::constant(true).until(self)
    }
    pub fn leads_to(self, q: Self) -> Self {
        self.implies(q.eventually()).always()
    }
    /// Some infinite path from the current state satisfies this formula.
    pub fn exists(self) -> Self {
        Self(Rc::new(Expr::Exists(self)))
    }
    /// Every infinite path from the current state satisfies this formula.
    pub fn forall(self) -> Self {
        !(!self).exists()
    }
}

type Letter = Formula<usize, ()>;
type Labels = Rc<Vec<bool>>;
struct Evaluator<'a, 'm, M: Model> {
    graph: &'a Graph<'m, M>,
    labels: HashMap<*const Expr<M::State>, Labels>,
    paths: HashMap<*const Expr<M::State>, Letter>,
}
impl<M: Model> Evaluator<'_, '_, M> {
    fn enter(&self, d: usize) -> Result<(), Reason> {
        self.graph.limits.poll()?;
        if d > 256 {
            return Err(Reason::Unsupported("CTL* depth exceeds 256".into()));
        }
        Ok(())
    }
    fn state(&mut self, f: &CtlStar<M::State>, d: usize) -> Result<Labels, Reason> {
        use Expr::*;
        self.enter(d)?;
        let id = Rc::as_ptr(&f.0);
        if let Some(labels) = self.labels.get(&id) {
            return Ok(labels.clone());
        }
        let v = match &*f.0 {
            Atom(_, test) => {
                let mut labels = Vec::with_capacity(self.graph.states.len());
                for s in &self.graph.states {
                    self.graph.limits.poll()?;
                    labels.push(test(s));
                }
                labels
            }
            Not(p) => self.state(p, d + 1)?.iter().map(|x| !*x).collect(),
            And(p, q) | Or(p, q) => {
                let and = matches!(&*f.0, And(..));
                let (l, r) = (self.state(p, d + 1)?, self.state(q, d + 1)?);
                l.iter()
                    .zip(r.iter())
                    .map(|(&x, &y)| if and { x && y } else { x || y })
                    .collect()
            }
            Exists(p) => {
                let path = self.path(p, d + 1)?;
                self.graph.existential_labels(path)?
            }
            _ => return Err(Reason::Invalid("unquantified CTL* path formula".into())),
        };
        let labels = Rc::new(v);
        self.labels.insert(id, labels.clone());
        Ok(labels)
    }
    fn path(&mut self, f: &CtlStar<M::State>, d: usize) -> Result<Letter, Reason> {
        use Expr::*;
        self.enter(d)?;
        let id = Rc::as_ptr(&f.0);
        if let Some(path) = self.paths.get(&id) {
            return Ok(path.clone());
        }
        let path = match &*f.0 {
            Atom(..) | Exists(_) => {
                let labels = self.state(f, d)?;
                let name = if let Atom(name, _) = &*f.0 {
                    name.as_str()
                } else {
                    "exists"
                };
                Letter::state(name, move |&i| labels[i])
            }
            Not(p) => !self.path(p, d + 1)?,
            And(p, q) => self.path(p, d + 1)?.and(self.path(q, d + 1)?),
            Or(p, q) => self.path(p, d + 1)?.or(self.path(q, d + 1)?),
            Next(p) => self.path(p, d + 1)?.next(),
            Until(p, q) => self.path(p, d + 1)?.until(self.path(q, d + 1)?),
            Release(p, q) => self.path(p, d + 1)?.release(self.path(q, d + 1)?),
        };
        self.paths.insert(id, path.clone());
        Ok(path)
    }
}

impl<M: Model> Graph<'_, M> {
    /// Evaluate a CTL* state formula at every reachable state, in graph order.
    /// Path quantifiers range over all completed paths, without fairness.
    /// Product limits apply separately to each distinct quantifier.
    pub fn ctl_star_labels(&self, f: &CtlStar<M::State>) -> Result<Vec<bool>, Reason> {
        let mut ev = Evaluator {
            graph: self,
            labels: HashMap::new(),
            paths: HashMap::new(),
        };
        let result = ev.state(f, 0)?;
        drop(ev);
        Ok(Rc::unwrap_or_clone(result))
    }

    /// Check all initial states. A violation identifies a failing initial
    /// state, not a linear counterexample to a branching-time claim.
    pub fn check_ctl_star(&self, f: &CtlStar<M::State>) -> Verdict {
        match self.ctl_star_labels(f) {
            Err(e) => Verdict::Inconclusive(e),
            Ok(v) => self
                .initial()
                .iter()
                .find(|&&i| !v[i])
                .map_or(Verdict::Verified, |&i| Verdict::Violated(self.path(i))),
        }
    }

    fn existential_labels(&self, path: Letter) -> Result<Vec<bool>, Reason> {
        // Arena builds the negation. Here we want accepting runs for path.
        let neg = !path;
        let (a, root) = Arena::negated(&neg)?;
        let n = self.states.len();
        let l = &self.limits;
        let mut keys = Vec::new();
        let mut ids = HashMap::new();
        for s in 0..n {
            l.poll()?;
            insert(&mut keys, &mut ids, (s, vec![root]), l)?;
        }
        let mut out = Vec::new();
        let mut count = 0usize;
        while out.len() < keys.len() {
            l.poll()?;
            let (s, obligations) = keys[out.len()].clone();
            let mut row = Vec::new();
            for edge in &self.out[s] {
                a.expand(&obligations, (&s, None, &edge.to), l, |next, defer| {
                    if l.product_edges.is_some_and(|cap| count >= cap) {
                        return Err(Reason::Product);
                    }
                    let t = insert(&mut keys, &mut ids, (edge.to, next), l)?;
                    let mut bits = Bits::default();
                    for (i, &u) in a.untils.iter().enumerate() {
                        bits.set(i as u32, !defer[u]);
                    }
                    row.push((t, bits));
                    count += 1;
                    Ok(())
                })?;
            }
            out.push(row);
        }
        drop(keys);
        drop(ids);
        let size = out.len();
        let component = parallel::partition(&out, l, 1, &vec![true; size])?;
        // An accepting SCC must contain an internal edge (even with no
        // untils), and for each until an internal edge not postponing it.
        // Strong connectivity lets a single walk visit all such edges.
        let mut reverse = vec![vec![]; size];
        let mut cyclic = vec![false; size];
        let mut seen = vec![Bits::default(); size];
        for (i, row) in out.iter().enumerate() {
            l.poll()?;
            let c = component[i];
            for (to, bits) in row {
                let j = *to as usize;
                reverse[j].push(i);
                if component[j] == c {
                    cyclic[c] = true;
                    for k in 0..a.untils.len() as u32 {
                        if bits.get(k) {
                            seen[c].set(k, true)
                        }
                    }
                }
            }
        }
        let mut work = Vec::new();
        let mut good = vec![false; size];
        for c in 0..size {
            if cyclic[c] && (0..a.untils.len() as u32).all(|k| seen[c].get(k)) {
                good[c] = true;
                work.push(c);
            }
        }
        while let Some(j) = work.pop() {
            l.poll()?;
            for &i in &reverse[j] {
                if !good[i] {
                    good[i] = true;
                    work.push(i)
                }
            }
        }
        // First n product keys correspond to the roots seeded above.
        good.truncate(n);
        Ok(good)
    }
}
