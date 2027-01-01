//! Branching-time model checking by bottom-up labeling of the completed graph.
use super::{CtlCertificate, CtlEvidence, Graph, Model, Reason, Verdict};
use std::{collections::HashMap, ops::Not, rc::Rc};

#[cfg(feature = "csr-reverse")]
type Reverse = super::csr::Rows<usize>;
#[cfg(not(feature = "csr-reverse"))]
type Reverse = Vec<Vec<usize>>;

#[derive(Clone, Copy)]
pub(super) enum Paths {
    All,
    Exists,
}

pub(super) enum Expr<S> {
    Constant(bool),
    State(String, Box<dyn Fn(&S) -> bool>),
    Not(Ctl<S>),
    And(Ctl<S>, Ctl<S>),
    Or(Ctl<S>, Ctl<S>),
    Next(Paths, Ctl<S>),
    Until(Paths, Ctl<S>, Ctl<S>),
    Globally(Paths, Ctl<S>),
}

/// A CTL state formula. Cloning shares subformulas. Atomic predicates must be pure.
#[doc = include_str!("../../docs/ctl.md")]
pub struct Ctl<S>(pub(super) Rc<Expr<S>>);

impl<S> Clone for Ctl<S> {
    fn clone(&self) -> Self {
        Self(self.0.clone())
    }
}

impl<S> Not for Ctl<S> {
    type Output = Self;
    fn not(self) -> Self {
        Self(Rc::new(Expr::Not(self)))
    }
}

impl<S> Ctl<S> {
    pub fn constant(value: bool) -> Self {
        Self(Rc::new(Expr::Constant(value)))
    }

    pub fn state(name: impl Into<String>, predicate: impl Fn(&S) -> bool + 'static) -> Self {
        Self(Rc::new(Expr::State(name.into(), Box::new(predicate))))
    }

    /// Descriptive name only. Distinct atoms may have the same name.
    pub fn atom_name(&self) -> Option<&str> {
        match &*self.0 {
            Expr::State(name, _) => Some(name),
            _ => None,
        }
    }

    pub fn and(self, other: Self) -> Self {
        Self(Rc::new(Expr::And(self, other)))
    }
    pub fn or(self, other: Self) -> Self {
        Self(Rc::new(Expr::Or(self, other)))
    }
    pub fn implies(self, other: Self) -> Self {
        (!self).or(other)
    }
    /// Some successor satisfies this formula.
    pub fn ex(self) -> Self {
        Self(Rc::new(Expr::Next(Paths::Exists, self)))
    }
    /// Every successor satisfies this formula.
    pub fn ax(self) -> Self {
        Self(Rc::new(Expr::Next(Paths::All, self)))
    }
    /// E [self U goal], strong until on some path.
    pub fn eu(self, goal: Self) -> Self {
        Self(Rc::new(Expr::Until(Paths::Exists, self, goal)))
    }
    /// A [self U goal], strong until on every path.
    pub fn au(self, goal: Self) -> Self {
        Self(Rc::new(Expr::Until(Paths::All, self, goal)))
    }
    /// Some path satisfies this formula eventually, possibly now.
    pub fn ef(self) -> Self {
        Self::constant(true).eu(self)
    }
    /// Every path satisfies this formula eventually, possibly now.
    pub fn af(self) -> Self {
        Self::constant(true).au(self)
    }
    /// Some infinite path satisfies this formula throughout.
    pub fn eg(self) -> Self {
        Self(Rc::new(Expr::Globally(Paths::Exists, self)))
    }
    /// Every infinite path satisfies this formula throughout.
    pub fn ag(self) -> Self {
        Self(Rc::new(Expr::Globally(Paths::All, self)))
    }

    pub(super) fn id(&self) -> *const Expr<S> {
        Rc::as_ptr(&self.0)
    }
}

impl<M: Model> Graph<'_, M> {
    /// Check CTL at all initial states, without fairness. For AG, the finite
    /// prefix reaches a nearest state falsifying its operand. Otherwise it
    /// identifies a failing initial state. A trace alone cannot prove a
    /// branching-time violation. Use [Self::ctl_labels] to inspect operands.
    pub fn check_ctl(&self, formula: &Ctl<M::State>) -> Verdict {
        let global = matches!(*formula.0, Expr::Globally(Paths::All, _));
        let target = match &*formula.0 {
            Expr::Globally(Paths::All, inner) => inner,
            _ => formula,
        };
        let labels = match self.ctl_labels(target) {
            Ok(labels) => labels,
            Err(reason) => return Verdict::Inconclusive(reason),
        };
        let failure = if global {
            // Every state in Graph is reachable, numbered in BFS order.
            labels.iter().position(|&ok| !ok)
        } else {
            self.initial().iter().copied().find(|&s| !labels[s])
        };
        match failure {
            None => Verdict::Verified,
            Some(i) => Verdict::Violated(self.path(i)),
        }
    }

    /// Truth of a CTL formula at each state in [Self::states] order.
    pub fn ctl_labels(&self, formula: &Ctl<M::State>) -> Result<Vec<bool>, Reason> {
        self.ctl_evaluate(formula, None)
    }

    /// Export the labels of every subformula and the discovery ranks of
    /// least fixed points. Use [Self::ctl_problem] to validate these separately.
    pub fn ctl_certificate(&self, formula: &Ctl<M::State>) -> Result<CtlCertificate, Reason> {
        let mut cert = CtlCertificate { rows: Vec::new() };
        self.ctl_evaluate(formula, Some(&mut cert))?;
        Ok(cert)
    }

    fn ctl_evaluate(
        &self,
        formula: &Ctl<M::State>,
        mut cert: Option<&mut CtlCertificate>,
    ) -> Result<Vec<bool>, Reason> {
        use Expr::*;
        self.limits.poll()?;
        let n = self.states.len();
        #[cfg(feature = "csr-reverse")]
        let reverse = Reverse::reverse(self)?;
        #[cfg(not(feature = "csr-reverse"))]
        let reverse = {
            let mut reverse = vec![Vec::new(); n];
            for (s, row) in self.out.iter().enumerate() {
                self.limits.poll()?;
                for edge in row {
                    reverse[edge.to].push(s);
                }
            }
            reverse
        };
        // Postorder over the formula DAG, keyed by identity, never by atom name.
        let mut values: HashMap<_, Vec<bool>> = HashMap::new();
        let mut work = vec![(formula, false)];
        while let Some((term, ready)) = work.pop() {
            self.limits.poll()?;
            if values.contains_key(&term.id()) {
                continue;
            }
            if !ready {
                work.push((term, true));
                match &*term.0 {
                    Constant(_) | State(..) => (),
                    Not(a) | Next(_, a) | Globally(_, a) => work.push((a, false)),
                    And(a, b) | Or(a, b) | Until(_, a, b) => {
                        work.push((b, false));
                        work.push((a, false));
                    }
                }
                continue;
            }
            let labels = |f: &Ctl<_>| &values[&f.id()];
            let mut ranks = Vec::new();
            let record = cert.is_some().then_some(&mut ranks);
            let value = match &*term.0 {
                Constant(v) => vec![*v; n],
                State(_, test) => {
                    let mut value = Vec::with_capacity(n);
                    for state in &self.states {
                        self.limits.poll()?;
                        value.push(test(state));
                    }
                    value
                }
                Not(a) => labels(a).iter().map(|v| !v).collect(),
                And(a, b) => labels(a)
                    .iter()
                    .zip(labels(b))
                    .map(|(x, y)| *x && *y)
                    .collect(),
                Or(a, b) => labels(a)
                    .iter()
                    .zip(labels(b))
                    .map(|(x, y)| *x || *y)
                    .collect(),
                Next(paths, a) => {
                    let child = labels(a);
                    self.out
                        .iter()
                        .map(|row| match paths {
                            Paths::All => row.iter().all(|e| child[e.to]),
                            Paths::Exists => row.iter().any(|e| child[e.to]),
                        })
                        .collect()
                }
                Until(paths, guard, goal) => self.ctl_until(
                    &reverse,
                    *paths,
                    Some(labels(guard)),
                    labels(goal).clone(),
                    record,
                )?,
                Globally(paths, a) => {
                    // EG p = !AF !p, AG p = !EF !p.
                    let dual = match paths {
                        Paths::All => Paths::Exists,
                        Paths::Exists => Paths::All,
                    };
                    let bad = labels(a).iter().map(|v| !v).collect();
                    self.ctl_until(&reverse, dual, None, bad, record)?
                        .into_iter()
                        .map(|v| !v)
                        .collect()
                }
            };
            if let Some(c) = &mut cert {
                c.rows.push(CtlEvidence {
                    labels: value.clone(),
                    ranks,
                });
            }
            values.insert(term.id(), value);
        }
        self.limits.poll()?;
        Ok(values.remove(&formula.id()).unwrap())
    }

    // Least fixed point of goal OR (guard AND pre(result)). The universal
    // predecessor counts every edge, including parallel actions and stutters.
    fn ctl_until(
        &self,
        reverse: &Reverse,
        paths: Paths,
        guard: Option<&[bool]>,
        result: Vec<bool>,
        mut ranks: Option<&mut Vec<usize>>,
    ) -> Result<Vec<bool>, Reason> {
        use super::ctl_step::{drive, threshold};
        if let Some(r) = &mut ranks {
            r.resize(result.len(), 0);
        }
        let work = (0..result.len()).filter(|&s| result[s]).collect();
        let needed = self
            .out
            .iter()
            .map(|row| threshold(matches!(paths, Paths::All), row.len()))
            .collect();
        let mut storage = UntilStorage {
            reverse,
            guard,
            limits: &self.limits,
            ranks,
            result,
            needed,
            work,
            discovery: 0,
            row: [].iter(),
            stopped: None,
        };
        if drive(&mut storage) {
            Ok(storage.result)
        } else {
            Err(storage.stopped.expect("poll failed without a reason"))
        }
    }
}

struct UntilStorage<'a> {
    reverse: &'a Reverse,
    guard: Option<&'a [bool]>,
    limits: &'a super::Limits,
    ranks: Option<&'a mut Vec<usize>>,
    result: Vec<bool>,
    needed: Vec<usize>,
    work: Vec<usize>,
    discovery: usize,
    row: std::slice::Iter<'a, usize>,
    stopped: Option<Reason>,
}

impl super::ctl_step::Storage for UntilStorage<'_> {
    fn pop(&mut self) -> bool {
        let Some(i) = self.work.pop() else {
            return false;
        };
        self.row = self.reverse[i].iter();
        true
    }

    fn poll(&mut self) -> bool {
        self.stopped = self.limits.poll().err();
        self.stopped.is_none()
    }

    fn predecessor(&mut self) -> Option<usize> {
        self.row.next().copied()
    }

    fn read(&self, pred: usize) -> (bool, bool, usize, usize) {
        (
            self.result[pred],
            self.guard.is_none_or(|g| g[pred]),
            self.needed[pred],
            self.discovery,
        )
    }

    fn wait(&mut self, pred: usize, left: usize) {
        self.needed[pred] = left;
    }

    fn push(&mut self, pred: usize, order: usize) {
        self.needed[pred] = 0;
        self.discovery = order;
        if let Some(r) = &mut self.ranks {
            r[pred] = order;
        }
        self.result[pred] = true;
        self.work.push(pred);
    }
}

impl<S: 'static> Ctl<S> {
    /// Embed a CTL formula into CTL* for a cross-check through either
    /// path backend. Use empty fairness and the same completed graph.
    /// Shared subformulas remain shared. The CTL* depth limit still applies.
    pub fn as_ctl_star(&self) -> Result<super::CtlStar<S>, Reason> {
        use super::CtlStar;
        use Expr::*;
        let quantify = |paths: Paths, path: CtlStar<S>| match paths {
            Paths::Exists => path.exists(),
            Paths::All => path.forall(),
        };
        let mut cache = HashMap::new();
        let mut stack = vec![(self, false, 0)];
        while let Some((f, ready, depth)) = stack.pop() {
            if depth > 256 {
                return Err(Reason::Unsupported("CTL* depth exceeds 256".into()));
            }
            if cache.contains_key(&f.id()) {
                continue;
            }
            if !ready {
                stack.push((f, true, depth));
                match &*f.0 {
                    Constant(_) | State(..) => (),
                    Not(a) | Next(_, a) | Globally(_, a) => stack.push((a, false, depth + 1)),
                    And(a, b) | Or(a, b) | Until(_, a, b) => {
                        stack.push((b, false, depth + 1));
                        stack.push((a, false, depth + 1));
                    }
                }
                continue;
            }
            let sub = |a: &Self| CtlStar::clone(&cache[&a.id()]);
            let result = match &*f.0 {
                Constant(v) => CtlStar::constant(*v),
                State(name, _) => {
                    let atom = f.clone();
                    CtlStar::state(name, move |s| match &*atom.0 {
                        State(_, test) => test(s),
                        _ => unreachable!(),
                    })
                }
                Not(a) => !sub(a),
                And(a, b) => sub(a).and(sub(b)),
                Or(a, b) => sub(a).or(sub(b)),
                Next(p, a) => quantify(*p, sub(a).next()),
                Until(p, a, b) => quantify(*p, sub(a).until(sub(b))),
                Globally(p, a) => quantify(*p, sub(a).always()),
            };
            cache.insert(f.id(), result);
        }
        Ok(cache.remove(&self.id()).unwrap())
    }
}

#[cfg(test)]
mod storage_tests {
    use super::super::{Limits, Reason, ctl_step::drive};
    use super::UntilStorage;
    use std::sync::{Arc, atomic::AtomicBool};

    #[test]
    fn universal_scan_counts_parallel_edges_and_skips_blocked_predecessors() {
        // 0 → 1 ⇉ 2, a self-loop on goal 2, and a blocked 3 → 2.
        let reverse = super::Reverse::from(vec![vec![], vec![0], vec![1, 1, 2, 3], vec![]]);
        for record in [false, true] {
            let mut ranks = vec![0; 4];
            let mut storage = UntilStorage {
                reverse: &reverse,
                guard: Some(&[true, true, true, false]),
                limits: &Limits::default(),
                ranks: record.then_some(&mut ranks),
                result: vec![false, false, true, false],
                needed: vec![1, 2, 1, 1],
                work: vec![2],
                discovery: 0,
                row: [].iter(),
                stopped: None,
            };
            assert!(drive(&mut storage));
            assert_eq!(storage.result, [true, true, true, false]);
            assert_eq!(storage.needed, [0, 0, 1, 1]);
            assert_eq!(storage.discovery, 2);
            assert!(storage.work.is_empty());
            assert_eq!(storage.stopped, None);
            assert_eq!(ranks, if record { [2, 1, 0, 0] } else { [0; 4] });
        }
    }

    #[test]
    fn cancellation_stops_before_the_first_predecessor() {
        let limits = Limits {
            cancel: Some(Arc::new(AtomicBool::new(true))),
            ..Limits::default()
        };
        let mut storage = UntilStorage {
            reverse: &super::Reverse::from(vec![vec![], vec![0, 1]]),
            guard: None,
            limits: &limits,
            ranks: None,
            result: vec![false, true],
            needed: vec![1, 1],
            work: vec![1],
            discovery: 0,
            row: [].iter(),
            stopped: None,
        };
        assert!(!drive(&mut storage));
        assert_eq!(storage.stopped, Some(Reason::Cancelled));
        assert_eq!(storage.result, [false, true]);
        assert_eq!(storage.discovery, 0);
        assert_eq!(storage.row.as_slice(), [0, 1]);
    }
}
