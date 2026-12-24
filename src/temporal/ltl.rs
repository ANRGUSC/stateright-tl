//! Compositional formulas and a lasso evaluator independent of tableau expansion.
use super::*;
use std::{ops::Not, rc::Rc};
pub(super) type Test<S, A> = dyn Fn(&S, Option<&A>, &S) -> bool;
pub(super) enum Expr<S, A> {
    Const(bool),
    /// The flag marks a test that reads only the source state.
    Atom(String, Box<Test<S, A>>, bool),
    Not(Formula<S, A>),
    And(Formula<S, A>, Formula<S, A>),
    Or(Formula<S, A>, Formula<S, A>),
    Next(Formula<S, A>),
    Until(Formula<S, A>, Formula<S, A>),
    Release(Formula<S, A>, Formula<S, A>),
}
/// Atomic propositions are evaluated at the source and its outgoing step.
pub struct Formula<S, A>(pub(super) Arc<Expr<S, A>>);
impl<S, A> Clone for Formula<S, A> {
    fn clone(&self) -> Self {
        Self(self.0.clone())
    }
}
impl<S, A> Not for Formula<S, A> {
    type Output = Self;
    fn not(self) -> Self {
        Self::new(Expr::Not(self))
    }
}
impl<S, A> Formula<S, A> {
    fn new(e: Expr<S, A>) -> Self {
        Self(Arc::new(e))
    }
    pub fn constant(v: bool) -> Self {
        Self::new(Expr::Const(v))
    }
    pub fn state(name: impl Into<String>, p: impl Fn(&S) -> bool + 'static) -> Self {
        Self::new(Expr::Atom(name.into(), Box::new(move |s, _, _| p(s)), true))
    }
    pub fn step(name: impl Into<String>, p: impl Fn(&S, Option<&A>, &S) -> bool + 'static) -> Self {
        Self::new(Expr::Atom(name.into(), Box::new(p), false))
    }
    pub fn and(self, b: Self) -> Self {
        Self::new(Expr::And(self, b))
    }
    pub fn or(self, b: Self) -> Self {
        Self::new(Expr::Or(self, b))
    }
    pub fn implies(self, b: Self) -> Self {
        (!self).or(b)
    }
    pub fn next(self) -> Self {
        Self::new(Expr::Next(self))
    }
    pub fn until(self, b: Self) -> Self {
        Self::new(Expr::Until(self, b))
    }
    pub fn release(self, b: Self) -> Self {
        Self::new(Expr::Release(self, b))
    }
    pub fn weak_until(self, b: Self) -> Self {
        b.clone().release(self.or(b))
    }
    pub fn always(self) -> Self {
        Self::constant(false).release(self)
    }
    pub fn eventually(self) -> Self {
        Self::constant(true).until(self)
    }
    pub fn leads_to(self, b: Self) -> Self {
        self.implies(b.eventually()).always()
    }
    pub fn all(xs: impl IntoIterator<Item = Self>) -> Self {
        Self::combine(xs, true)
    }
    pub fn any(xs: impl IntoIterator<Item = Self>) -> Self {
        Self::combine(xs, false)
    }
    fn combine(xs: impl IntoIterator<Item = Self>, and: bool) -> Self {
        let mut level: Vec<Self> = xs.into_iter().collect();
        while level.len() > 1 {
            level = level
                .chunks(2)
                .map(|pair| match pair {
                    [a, b] if and => a.clone().and(b.clone()),
                    [a, b] => a.clone().or(b.clone()),
                    _ => pair[0].clone(),
                })
                .collect()
        }
        level.pop().unwrap_or_else(|| Self::constant(and))
    }
    /// Pull a specification back along a state map and an optional action observation.
    pub fn pullback<T, B>(
        &self,
        state: impl Fn(&T) -> S + Clone + 'static,
        action: impl Fn(&T, Option<&B>, &T) -> Option<A> + Clone + 'static,
    ) -> Formula<T, B>
    where
        S: 'static,
        A: 'static,
    {
        use Expr::*;
        let sub = |p: &Self| p.pullback(state.clone(), action.clone());
        match self.0.as_ref() {
            Const(v) => Formula::constant(*v),
            Atom(n, ..) => {
                let e = self.clone();
                Formula::step(n.clone(), move |s, a, t| {
                    let Atom(_, p, _) = e.0.as_ref() else {
                        unreachable!()
                    };
                    p(&state(s), action(s, a, t).as_ref(), &state(t))
                })
            }
            Not(a) => !sub(a),
            And(a, b) => sub(a).and(sub(b)),
            Or(a, b) => sub(a).or(sub(b)),
            Next(a) => sub(a).next(),
            Until(a, b) => sub(a).until(sub(b)),
            Release(a, b) => sub(a).release(sub(b)),
        }
    }
}
impl<M: Model> Graph<'_, M> {
    /// Evaluate a formula on a lasso by least/greatest fixed points.
    pub fn holds(&self, t: &Trace, p: &Formula<M::State, M::Action>) -> Option<bool> {
        self.holds_within(t, p, &Limits::default()).ok().flatten()
    }
    /// As `holds`, but give up at a deadline or cancellation.
    pub(super) fn holds_within(
        &self,
        t: &Trace,
        p: &Formula<M::State, M::Action>,
        limits: &Limits,
    ) -> Result<Option<bool>, Reason> {
        if !self.connected(t) || t.cycle.is_empty() {
            return Ok(None);
        }
        let steps: Vec<_> = t.prefix.iter().chain(&t.cycle).copied().collect();
        let atom = |test: &Test<_, _>, i: usize| {
            let (s, k) = steps[i];
            let e = &self.out[s][k];
            test(&self.states[s], e.action.as_ref(), &self.states[e.to])
        };
        let mut word = Word {
            n: steps.len(),
            loop_at: t.prefix.len(),
            atom: &atom,
            limits,
            shared: HashMap::new(),
        };
        Ok(Some(word.values(p)?[0]))
    }
}
/// Truth at each of n positions of a word that returns from the last to
/// loop_at. The callback evaluates an atom at a position.
pub(super) fn word<S, A>(
    n: usize,
    loop_at: usize,
    p: &Formula<S, A>,
    atom: &dyn Fn(&Test<S, A>, usize) -> bool,
) -> Vec<bool> {
    let mut word = Word {
        n,
        loop_at,
        atom,
        limits: &Limits::default(),
        shared: HashMap::new(),
    };
    let values = word.values(p).expect("nothing limits this evaluation");
    values.to_vec()
}
struct Word<'a, S, A> {
    n: usize,
    loop_at: usize,
    atom: &'a dyn Fn(&Test<S, A>, usize) -> bool,
    limits: &'a Limits,
    /// Values of subformulas that may occur again. Without this, sharing costs exponential time.
    shared: HashMap<usize, Rc<[bool]>>,
}
impl<S, A> Word<'_, S, A> {
    fn values(&mut self, p: &Formula<S, A>) -> Result<Rc<[bool]>, Reason> {
        use Expr::*;
        let key = Arc::as_ptr(&p.0) as usize;
        if let Some(w) = self.shared.get(&key) {
            return Ok(w.clone());
        }
        self.limits.poll()?;
        let (n, loop_at) = (self.n, self.loop_at);
        let w: Rc<[bool]> = match p.0.as_ref() {
            Const(v) => (0..n).map(|_| *v).collect(),
            Atom(_, test, _) => (0..n).map(|i| (self.atom)(&**test, i)).collect(),
            Not(a) => self.values(a)?.iter().map(|x| !x).collect(),
            And(a, b) => {
                let (x, y) = (self.values(a)?, self.values(b)?);
                x.iter().zip(&*y).map(|(x, y)| *x && *y).collect()
            }
            Or(a, b) => {
                let (x, y) = (self.values(a)?, self.values(b)?);
                x.iter().zip(&*y).map(|(x, y)| *x || *y).collect()
            }
            Next(a) => {
                let x = self.values(a)?;
                x[1..].iter().chain([&x[loop_at]]).copied().collect()
            }
            Until(a, b) | Release(a, b) => {
                let (x, y) = (self.values(a)?, self.values(b)?);
                let greatest = matches!(p.0.as_ref(), Release(..));
                let mut value = greatest;
                let mut w = vec![false; n];
                // A monotone unary Boolean function is constant or identity. One sweep
                // of the loop fixes its entry, a second fills the loop and prefix.
                for i in (loop_at..n).rev().chain((0..n).rev()) {
                    value = if greatest {
                        y[i] && (x[i] || value)
                    } else {
                        y[i] || (x[i] && value)
                    };
                    w[i] = value;
                }
                w.into()
            }
        };
        if Arc::strong_count(&p.0) > 1 {
            self.shared.insert(key, w.clone());
        }
        Ok(w)
    }
}
