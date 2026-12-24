//! CTL* by eliminating innermost path quantifiers. Each path formula uses
//! one product shared by all possible starting states. Its acceptance combines
//! a Büchi set per until with a Streett pair per fairness class.
use super::{
    ltl::word,
    product::{Arena, insert},
    *,
};
use std::{ops::Not, rc::Rc};
use tlx_live::{Bits, Fairness as Class, Graph as Live};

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

/// An infinite path satisfying a path formula, with a route to its first state.
/// The formula holds from hop `from` of the prefix followed by the cycle.
/// The whole trace starts in an initial state, so [Graph::replay],
/// [Graph::display] and [Graph::fair] apply to it.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct PathWitness {
    pub trace: Trace,
    pub from: usize,
}

/// Replayable evidence for nested CTL* on a supplied completed graph.
/// Rows follow the depth-first order of distinct quantified subformulas.
/// Keep the formula's sharing structure when validating the evidence.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CtlStarCertificate {
    pub labels: Vec<bool>,
    pub feasible: Vec<bool>,
    pub rows: Vec<Vec<Trace>>,
}

struct Step {
    to: u32,
    slot: u32,
    /// Fairness classes taken, then untils not postponed.
    bits: Bits,
}
impl parallel::Target for Step {
    fn target(&self) -> usize {
        self.to as usize
    }
}
/// Product of the graph and a path formula, with every accepting region.
struct Product {
    /// The first nodes are the seeds, in order.
    state: Vec<usize>,
    out: Vec<Vec<Step>>,
    /// Least member of the accepting region containing a node.
    region: Vec<Option<usize>>,
    classes: usize,
    untils: usize,
}
/// Fairness classes evaluated on the full graph. Absent without fairness.
type Assumptions = Option<(Live, Vec<Class>)>;

enum Search {
    Shared,
    Kernel(lower::Tables),
    Audited(lower::Tables),
}

struct Evaluator<'a, 'm, M: Model> {
    graph: &'a Graph<'m, M>,
    fair: Assumptions,
    search: Search,
    evidence: lower::Evidence,
    labels: HashMap<*const Expr<M::State>, Labels>,
    paths: HashMap<*const Expr<M::State>, Letter>,
}
impl<'a, 'm, M: Model> Evaluator<'a, 'm, M> {
    fn new(graph: &'a Graph<'m, M>, fs: &[Fairness<M::State, M::Action>]) -> Result<Self, Reason> {
        Ok(Self {
            graph,
            search: Search::Shared,
            evidence: lower::Evidence::Ignore,
            fair: if fs.is_empty() {
                None
            } else {
                Some(graph.valuations(fs)?)
            },
            labels: HashMap::new(),
            paths: HashMap::new(),
        })
    }
    fn audited(
        graph: &'a Graph<'m, M>,
        fs: &[Fairness<M::State, M::Action>],
    ) -> Result<Self, Reason> {
        let mut ev = Self::new(graph, fs)?;
        ev.search = Search::Audited(graph.fair_tables(fs)?);
        Ok(ev)
    }

    // Finish the comparison before this row can be cached or substituted into
    // an enclosing path. Nested errors can disappear in the root formula.
    fn quantify(&mut self, path: Letter) -> Result<Vec<bool>, Reason> {
        let g = self.graph;
        match &mut self.search {
            Search::Shared => g.existential_labels(path, &self.fair),
            Search::Kernel(t) => g.kernel_exists(t, &path, &mut self.evidence),
            Search::Audited(t) => {
                let row = g.existential_labels(path.clone(), &self.fair)?;
                let reference = g.kernel_exists(t, &path, &mut self.evidence)?;
                if !shared_step::agrees(&row, &reference, g.states.len()) {
                    return Err(Reason::Internal(
                        "CTL* shared/kernel row disagreement".into(),
                    ));
                }
                g.limits.poll()?;
                Ok(row)
            }
        }
    }

    fn witness(
        &mut self,
        path: &CtlStar<M::State>,
        fs: &[Fairness<M::State, M::Action>],
        id: usize,
    ) -> Result<Option<PathWitness>, Reason> {
        let letter = self.path(path, 0)?;
        let g = self.graph;
        let p = g.star_product(letter.clone(), &self.fair, id..id + 1)?;
        let Some((prefix, cycle)) = p.lasso(&self.fair, &g.limits)? else {
            return Ok(None);
        };
        let hop = |(i, k): (usize, usize)| (p.state[i], p.out[i][k].slot as usize);
        let mut trace = g.path(id);
        let from = trace.prefix.len();
        trace.prefix.extend(prefix.into_iter().map(hop));
        trace.cycle = cycle.into_iter().map(hop).collect();
        let steps: Vec<_> = trace.prefix.iter().chain(&trace.cycle).collect();
        let truth = word(steps.len(), trace.prefix.len(), &letter, &|test, i| {
            let &(s, k) = steps[i];
            test(&s, None, &g.out[s][k].to)
        });
        if !g.fair(&trace, fs) || !truth[from] {
            return Err(Reason::Internal("witness failed semantic check".into()));
        }
        Ok(Some(PathWitness { trace, from }))
    }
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
                self.quantify(path)?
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

/// A path formula whose satisfaction from one state explains why `f` has
/// the given truth value there. None when no single path is enough.
fn evidence<S>(
    f: &CtlStar<S>,
    value: bool,
    at: &impl Fn(&CtlStar<S>) -> Option<bool>,
) -> Option<CtlStar<S>> {
    use Expr::*;
    match (&*f.0, value) {
        (Not(p), _) => evidence(p, !value, at),
        (Exists(p), true) => Some(p.clone()),
        // One operand decides the result. Prefer one that has a path.
        (And(p, q), false) | (Or(p, q), true) => [p, q]
            .into_iter()
            .filter(|g| at(g) == Some(value))
            .find_map(|g| evidence(g, value, at)),
        _ => None,
    }
}

/// The labels already decided the violation. A limit reached while looking for
/// its path must not hide that, but a failed or missing path means the labels
/// themselves are in doubt.
fn explained(
    found: Result<Option<PathWitness>, Reason>,
    state_only: impl FnOnce() -> Trace,
) -> Result<Verdict, Reason> {
    match found {
        Ok(Some(w)) => Ok(Verdict::Violated(w.trace)),
        Ok(None) => Err(Reason::Internal("label without a path".into())),
        Err(Reason::Timeout | Reason::Cancelled | Reason::Product) => {
            Ok(Verdict::Violated(state_only()))
        }
        Err(e) => Err(e),
    }
}

impl<M: Model> Graph<'_, M> {
    /// Evaluate a CTL* state formula at every reachable state, in graph order.
    /// Path quantifiers range over all completed paths, without fairness.
    /// Product limits apply separately to each distinct quantifier.
    pub fn ctl_star_labels(&self, f: &CtlStar<M::State>) -> Result<Vec<bool>, Reason> {
        self.fair_ctl_star_labels(f, &[])
    }

    /// Evaluate with **every** path quantifier, however deeply nested,
    /// restricted to paths satisfying all the fairness assumptions. Where a
    /// state has no fair path, `exists` is false and `forall` is vacuously
    /// true. [Self::check_fair_ctl_star] detects that case.
    pub fn fair_ctl_star_labels(
        &self,
        f: &CtlStar<M::State>,
        fs: &[Fairness<M::State, M::Action>],
    ) -> Result<Vec<bool>, Reason> {
        let mut ev = Evaluator::new(self, fs)?;
        let result = ev.state(f, 0)?;
        drop(ev);
        self.limits.poll()?;
        Ok(Rc::unwrap_or_clone(result))
    }

    /// Run the shared product and check every existential label row against
    /// the serial kernel before using it, including nested quantifiers.
    /// Returns local truth values even where fairness is infeasible.
    /// Both backends must finish. Each search has its own product budget.
    /// Fairness predicates are evaluated independently and must be pure.
    pub fn audited_ctl_star_labels(
        &self,
        f: &CtlStar<M::State>,
        fs: &[Fairness<M::State, M::Action>],
    ) -> Result<Vec<bool>, Reason> {
        let mut ev = Evaluator::audited(self, fs)?;
        let labels = ev.state(f, 0)?;
        drop(ev);
        self.limits.poll()?;
        Ok(Rc::unwrap_or_clone(labels))
    }

    /// Cross-check the shared product on every query and, with fairness,
    /// check feasibility at every vertex too. Disagreement is inconclusive.
    /// A violation identifies a failing root only. This opt-in audit shares
    /// the formula traversal and atomic predicates across the two searches.
    pub fn check_audited_ctl_star(
        &self,
        f: &CtlStar<M::State>,
        fs: &[Fairness<M::State, M::Action>],
    ) -> Verdict {
        let run = || {
            let mut ev = Evaluator::audited(self, fs)?;
            let labels = ev.state(f, 0)?;
            let feasible = if fs.is_empty() {
                vec![true; self.states.len()]
            } else {
                ev.quantify(Letter::constant(true))?
            };
            self.limits.poll()?;
            Ok(self.kernel_verdict(&labels, &feasible))
        };
        run().unwrap_or_else(Verdict::Inconclusive)
    }

    /// Recompute each existential subquery through the Lean-verified LTL
    /// kernel, batching negative roots. Useful for independent checks of the shared
    /// product on small models. The Rust reduction itself is not verified.
    /// Like [Self::fair_ctl_star_labels], these are local truth values, even
    /// at states without fair continuations. Limits apply per kernel call.
    pub fn kernel_ctl_star_labels(
        &self,
        f: &CtlStar<M::State>,
        fs: &[Fairness<M::State, M::Action>],
    ) -> Result<Vec<bool>, Reason> {
        let mut ev = Evaluator::new(self, &[])?;
        ev.search = Search::Kernel(self.fair_tables(fs)?);
        let result = ev.state(f, 0)?;
        drop(ev);
        self.limits.poll()?;
        Ok(Rc::unwrap_or_clone(result))
    }

    /// Check initial states with the LTL kernel backend.
    /// A violation identifies a failing root only. As in
    /// [Self::check_fair_ctl_star], a feasible failure takes precedence over
    /// a different initial state without a fair path.
    pub fn check_kernel_ctl_star(
        &self,
        f: &CtlStar<M::State>,
        fs: &[Fairness<M::State, M::Action>],
    ) -> Verdict {
        match self.kernel_rows(f, fs, lower::Evidence::Ignore) {
            Ok((labels, feasible, _)) => self.kernel_verdict(&labels, &feasible),
            Err(e) => Verdict::Inconclusive(e),
        }
    }

    /// Record one fair lasso per positive root per existential subquery.
    /// The final row covers feasibility when fairness assumptions are present.
    /// Each lasso starts at its own local state, possibly a noninitial one.
    pub fn ctl_star_certificate(
        &self,
        f: &CtlStar<M::State>,
        fs: &[Fairness<M::State, M::Action>],
    ) -> Result<CtlStarCertificate, Reason> {
        let mode = lower::Evidence::Collect(Vec::new());
        let (labels, feasible, evidence) = self.kernel_rows(f, fs, mode)?;
        let lower::Evidence::Collect(rows) = evidence else {
            unreachable!()
        };
        Ok(CtlStarCertificate {
            labels: Rc::unwrap_or_clone(labels),
            feasible,
            rows,
        })
    }

    /// Validate against the caller's own graph, formula DAG and assumptions.
    /// Replay positive traces and re-search remaining roots for each row.
    /// Returns an error on malformed evidence or resource limits. A validated
    /// violation identifies an initial state rather than a single path.
    pub fn validate_ctl_star(
        &self,
        f: &CtlStar<M::State>,
        fs: &[Fairness<M::State, M::Action>],
        cert: CtlStarCertificate,
    ) -> Result<Verdict, Reason> {
        let mode = lower::Evidence::Replay(cert.rows.into_iter());
        let (labels, feasible, evidence) = self.kernel_rows(f, fs, mode)?;
        if !matches!(evidence, lower::Evidence::Replay(rows) if rows.len() == 0)
            || *labels != cert.labels
            || feasible != cert.feasible
        {
            return Err(Reason::Invalid("inconsistent CTL* certificate".into()));
        }
        Ok(self.kernel_verdict(&labels, &feasible))
    }

    fn kernel_rows(
        &self,
        f: &CtlStar<M::State>,
        fs: &[Fairness<M::State, M::Action>],
        evidence: lower::Evidence,
    ) -> Result<(Labels, Vec<bool>, lower::Evidence), Reason> {
        let mut ev = Evaluator::new(self, &[])?;
        ev.search = Search::Kernel(self.fair_tables(fs)?);
        ev.evidence = evidence;
        let labels = ev.state(f, 0)?;
        let feasible = if fs.is_empty() {
            vec![true; self.states.len()]
        } else {
            ev.quantify(Letter::constant(true))?
        };
        self.limits.poll()?;
        Ok((labels, feasible, ev.evidence))
    }

    fn kernel_verdict(&self, labels: &[bool], feasible: &[bool]) -> Verdict {
        let mut missing = false;
        for &i in self.initial() {
            if !feasible[i] {
                missing = true;
            } else if !labels[i] {
                return Verdict::Violated(self.path(i));
            }
        }
        if missing {
            Verdict::Inconclusive(Reason::NoFairBehavior)
        } else {
            Verdict::Verified
        }
    }

    /// Check all initial states without fairness. A violation identifies a
    /// failing initial state, not a linear counterexample to a branching-time
    /// claim. For a path that refutes a universal claim, pass no assumptions to
    /// [Self::check_fair_ctl_star].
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

    /// Check all initial states, with every path quantifier restricted to
    /// fair paths. A violation starts in a failing initial state. If its cycle
    /// is nonempty, the trace is a fair path that refutes a universal claim
    /// and has been checked again by the lasso evaluator. An empty cycle only
    /// identifies the state. Either no single path explains the failure, as for
    /// an existential claim, or a limit was reached while looking for one.
    ///
    /// The result is `NoFairBehavior` when some initial state has no fair path
    /// and no other initial state fails. Every state along a fair path has a
    /// fair path, so nested quantifiers are never vacuous where they matter.
    pub fn check_fair_ctl_star(
        &self,
        f: &CtlStar<M::State>,
        fs: &[Fairness<M::State, M::Action>],
    ) -> Verdict {
        let run = || {
            let mut ev = Evaluator::new(self, fs)?;
            let labels = ev.state(f, 0)?;
            let feasible = match ev.fair {
                None => vec![true; self.states.len()],
                Some(_) => self.existential_labels(Letter::constant(true), &ev.fair)?,
            };
            let bad = |&&i: &&usize| feasible[i] && !labels[i];
            let Some(&i) = self.initial().iter().find(bad) else {
                return if self.initial().iter().all(|&i| feasible[i]) {
                    Ok(Verdict::Verified)
                } else {
                    Err(Reason::NoFairBehavior)
                };
            };
            let value = |g: &CtlStar<_>| ev.labels.get(&Rc::as_ptr(&g.0)).map(|v| v[i]);
            let Some(path) = evidence(f, false, &value) else {
                return Ok(Verdict::Violated(self.path(i)));
            };
            explained(ev.witness(&path, fs, i), || self.path(i))
        };
        run().unwrap_or_else(Verdict::Inconclusive)
    }

    /// Find a fair path from the state with index `id` satisfying a path
    /// formula, or None if there is none. This is evidence for
    /// `path.exists()`, or against `(!path).forall()`, at any reachable state.
    /// The path is checked again without using the product. That check takes
    /// the truth of nested quantifiers from the labels. To examine one, ask for
    /// a witness at a state along the path.
    pub fn ctl_star_witness(
        &self,
        path: &CtlStar<M::State>,
        fs: &[Fairness<M::State, M::Action>],
        id: usize,
    ) -> Result<Option<PathWitness>, Reason> {
        if id >= self.states.len() {
            return Err(Reason::Invalid("no such state".into()));
        }
        Evaluator::new(self, fs)?.witness(path, fs, id)
    }

    /// States from which some fair path satisfies the formula.
    fn existential_labels(&self, path: Letter, fair: &Assumptions) -> Result<Vec<bool>, Reason> {
        let n = self.states.len();
        let p = self.star_product(path, fair, 0..n)?;
        let l = &self.limits;
        let mut reverse = vec![vec![]; p.out.len()];
        for (i, row) in p.out.iter().enumerate() {
            l.poll()?;
            for e in row {
                reverse[e.to as usize].push(i as u32);
            }
        }
        let mut good: Vec<_> = p.region.iter().map(Option::is_some).collect();
        let mut work: Vec<_> = (0..good.len()).filter(|&i| good[i]).collect();
        while let Some(j) = work.pop() {
            l.poll()?;
            for &i in &reverse[j] {
                if !good[i as usize] {
                    good[i as usize] = true;
                    work.push(i as usize)
                }
            }
        }
        // First n product keys correspond to the seeds.
        good.truncate(n);
        Ok(good)
    }

    fn star_product(
        &self,
        path: Letter,
        fair: &Assumptions,
        seeds: std::ops::Range<usize>,
    ) -> Result<Product, Reason> {
        // Arena builds the negation. Here we want accepting runs for path.
        let neg = !path;
        let (a, root) = Arena::negated(&neg)?;
        let l = &self.limits;
        let offset = fair.as_ref().map_or(0, |(_, classes)| classes.len());
        if offset + a.untils.len() >= u32::MAX as usize {
            return Err(Reason::Product);
        }
        let mut keys = Vec::new();
        let mut ids = HashMap::new();
        for s in seeds {
            l.poll()?;
            insert(&mut keys, &mut ids, (s, vec![root]), l)?;
        }
        let mut out = Vec::new();
        let mut count = 0usize;
        while out.len() < keys.len() {
            l.poll()?;
            let (s, obligations) = keys[out.len()].clone();
            let mut row = Vec::new();
            for (k, edge) in self.out[s].iter().enumerate() {
                let slot = u32::try_from(k).map_err(|_| Reason::Edges)?;
                a.expand(&obligations, (&s, None, &edge.to), l, |next, defer| {
                    if l.product_edges.is_some_and(|cap| count >= cap) {
                        return Err(Reason::Product);
                    }
                    let to = insert(&mut keys, &mut ids, (edge.to, next), l)?;
                    let mut bits = fair
                        .as_ref()
                        .map_or_else(Bits::default, |(base, _)| base.edges[s][k].1.clone());
                    for (i, &u) in a.untils.iter().enumerate() {
                        bits.set((offset + i) as u32, !defer[u]);
                    }
                    row.push(Step { to, slot, bits });
                    count += 1;
                    Ok(())
                })?;
            }
            out.push(row);
        }
        drop(ids);
        let state: Vec<_> = keys.into_iter().map(|(s, _)| s).collect();
        let region = self.regions(&state, &out, fair, a.untils.len())?;
        Ok(Product {
            state,
            out,
            region,
            classes: offset,
            untils: a.untils.len(),
        })
    }

    /// All maximal sets of product nodes that one accepting run can visit
    /// forever. Strong connectivity lets a single walk use every internal edge,
    /// so a set is accepting iff it has an internal edge and
    /// * for each until, an internal edge not postponing it,
    /// * for each weak class, an internal edge taking it or a disabled node,
    /// * for each strong class, an internal edge taking it or no enabled node.
    ///
    /// A strong class must meet the weak condition too. Failing any of the first
    /// three rules out every subset. Failing only the last rules out just the
    /// enabled nodes, so remove them and decompose the rest again. That class
    /// is never enabled there again, so there are at most as many further
    /// rounds as strong classes.
    fn regions(
        &self,
        state: &[usize],
        out: &[Vec<Step>],
        fair: &Assumptions,
        untils: usize,
    ) -> Result<Vec<Option<usize>>, Reason> {
        let l = &self.limits;
        let n = out.len();
        let none = vec![];
        let classes = fair.as_ref().map_or(&none, |(_, classes)| classes);
        let enabled = |i: usize, k: usize| {
            fair.as_ref()
                .is_some_and(|(base, _)| base.state_bits[state[i]].get(k as u32))
        };
        let mut region = vec![None; n];
        let mut active = vec![true; n];
        let mut left = n;
        while left > 0 {
            let label = parallel::partition(out, l, 1, &active)?;
            let mut cyclic = vec![false; n];
            let mut taken = vec![Bits::default(); n];
            let mut on = vec![Bits::default(); n];
            let mut off = vec![Bits::default(); n];
            for i in (0..n).filter(|&i| active[i]) {
                l.poll()?;
                let c = label[i];
                for e in &out[i] {
                    let j = e.to as usize;
                    // Inactive nodes carry an arbitrary label.
                    if active[j] && label[j] == c {
                        cyclic[c] = true;
                        for k in 0..(classes.len() + untils) as u32 {
                            if e.bits.get(k) {
                                taken[c].set(k, true)
                            }
                        }
                    }
                }
                for k in 0..classes.len() {
                    let seen = if enabled(i, k) { &mut on } else { &mut off };
                    seen[c].set(k as u32, true);
                }
            }
            for i in 0..n {
                if !active[i] {
                    continue;
                }
                l.poll()?;
                let c = label[i];
                let missing = |k: usize| !taken[c].get(k as u32);
                let dead = !cyclic[c]
                    || (classes.len()..classes.len() + untils).any(missing)
                    || (0..classes.len()).any(|k| missing(k) && !off[c].get(k as u32));
                let starved = |k: usize| classes[k].strong && missing(k) && on[c].get(k as u32);
                if !dead {
                    if !(0..classes.len()).any(starved) {
                        region[i] = Some(c);
                    } else if !(0..classes.len()).any(|k| starved(k) && enabled(i, k)) {
                        continue;
                    }
                }
                active[i] = false;
                left -= 1;
            }
        }
        Ok(region)
    }
}

type Walk = Vec<(usize, usize)>;
impl Product {
    /// Shortest walk from a node to an edge accepted by the test, inclusive.
    /// With a region, stay inside it.
    fn walk(
        &self,
        from: usize,
        region: Option<usize>,
        l: &Limits,
        accept: impl Fn(usize, &Step) -> bool,
    ) -> Result<Option<Walk>, Reason> {
        let mut parent = HashMap::from([(from, None)]);
        let mut queue = vec![from];
        let mut head = 0;
        while head < queue.len() {
            l.poll()?;
            let i = queue[head];
            head += 1;
            for (k, e) in self.out[i].iter().enumerate() {
                let to = e.to as usize;
                if region.is_some() && self.region[to] != region {
                    continue;
                }
                if accept(i, e) {
                    let mut walk = vec![(i, k)];
                    let mut at = i;
                    while let Some(step) = parent[&at] {
                        walk.push(step);
                        at = step.0;
                    }
                    walk.reverse();
                    return Ok(Some(walk));
                }
                parent.entry(to).or_insert_with(|| {
                    queue.push(to);
                    Some((i, k))
                });
            }
        }
        Ok(None)
    }

    /// From seed 0 to an accepting region and around a cycle there.
    fn lasso(&self, fair: &Assumptions, l: &Limits) -> Result<Option<(Walk, Walk)>, Reason> {
        let mut prefix = vec![];
        if self.region[0].is_none() {
            match self.walk(0, None, l, |_, e| self.region[e.to as usize].is_some())? {
                Some(walk) => prefix = walk,
                None => return Ok(None),
            }
        }
        let end = |w: &Walk, start| w.last().map_or(start, |&(i, k)| self.out[i][k].to as usize);
        let entry = end(&prefix, 0);
        let region = self.region[entry];
        let broken = || Reason::Internal("broken accepting region".into());
        let mut cycle: Walk = vec![];
        // Skip a requirement that the cycle built so far already meets.
        let extend = |cycle: &mut Walk, accept: &dyn Fn(usize, &Step) -> bool| {
            if !cycle.iter().any(|&(i, k)| accept(i, &self.out[i][k])) {
                let walk = self.walk(end(cycle, entry), region, l, accept)?;
                cycle.extend(walk.ok_or_else(broken)?);
            }
            Ok::<_, Reason>(())
        };
        let members: Vec<_> = (0..self.out.len())
            .filter(|&i| self.region[i] == region)
            .collect();
        for k in 0..(self.classes + self.untils) as u32 {
            l.poll()?;
            let takes = |_: usize, e: &Step| e.bits.get(k);
            let internal = |e: &&Step| self.region[e.to as usize] == region;
            if members
                .iter()
                .any(|&i| self.out[i].iter().filter(internal).any(|e| takes(i, e)))
            {
                extend(&mut cycle, &takes)?;
            } else if let Some((base, classes)) = fair {
                // Nothing takes a strong class only if nothing here enables it.
                if !classes.get(k as usize).ok_or_else(broken)?.strong {
                    extend(&mut cycle, &|i, _| !base.state_bits[self.state[i]].get(k))?;
                }
            } else {
                return Err(broken());
            }
        }
        if cycle.is_empty() || end(&cycle, entry) != entry {
            let home = self.walk(end(&cycle, entry), region, l, |_, e| e.to as usize == entry)?;
            cycle.extend(home.ok_or_else(broken)?);
        }
        Ok(Some((prefix, cycle)))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn shared_gate_checks_every_bit_and_both_lengths() {
        let row = vec![false, true, false];
        for n in 0..=4 {
            for mask in 0..(1 << n) {
                let other = (0..n).map(|i| mask & (1 << i) != 0).collect();
                for states in 0..=4 {
                    let expected = row == other && row.len() == states;
                    assert_eq!(shared_step::agrees(&row, &other, states), expected);
                    assert_eq!(shared_step::agrees(&other, &row, states), expected);
                }
            }
        }
    }

    #[test]
    fn limits_do_not_hide_a_violation_but_failed_evidence_does() {
        let trace = |cycle| Trace {
            start: 0,
            prefix: vec![],
            cycle,
        };
        let (path, bare) = (trace(vec![(0, 0)]), trace(vec![]));
        let run = |found| explained(found, || bare.clone());
        let found = PathWitness {
            trace: path.clone(),
            from: 0,
        };
        assert_eq!(run(Ok(Some(found))), Ok(Verdict::Violated(path)));
        for limit in [Reason::Timeout, Reason::Cancelled, Reason::Product] {
            assert_eq!(run(Err(limit)), Ok(Verdict::Violated(bare.clone())));
        }
        assert!(matches!(run(Ok(None)), Err(Reason::Internal(_))));
        let broken = Reason::Internal("witness failed semantic check".into());
        assert_eq!(run(Err(broken.clone())), Err(broken));
    }
}
