//! Generalized Büchi tableau with transition acceptance, generated only on reachable edges.
use super::{ltl::Expr, *};
use std::{cell::OnceCell, hash::BuildHasher};
use tlx_live::{Bits, Fairness as Class, Graph as Live};

#[derive(Clone, Copy)]
enum Node {
    C(bool),
    /// An atom of the formula, by index, and whether it is negated.
    Lit(usize, bool),
    Both(usize, usize),
    Either(usize, usize),
    X(usize),
    U(usize, usize),
    R(usize, usize),
}
struct Atom<'a, S, A> {
    test: &'a ltl::Test<S, A>,
    /// It reads only the source state.
    local: bool,
}
pub(super) struct Arena<'a, S, A> {
    nodes: Vec<Node>,
    atoms: Vec<Atom<'a, S, A>>,
    ids: HashMap<(usize, bool), usize>,
    pub(super) untils: Vec<usize>,
}
impl<'a, S, A> Arena<'a, S, A> {
    pub(super) fn negated(p: &'a Formula<S, A>) -> Result<(Self, usize), Reason> {
        let mut a = Self {
            nodes: vec![],
            atoms: vec![],
            ids: HashMap::new(),
            untils: vec![],
        };
        let root = a.nnf(p, true, 0)?;
        Ok((a, root))
    }
    fn nnf(&mut self, f: &'a Formula<S, A>, neg: bool, depth: usize) -> Result<usize, Reason> {
        if depth > 256 {
            return Err(Reason::Unsupported("formula depth exceeds 256".into()));
        }
        let ptr = Arc::as_ptr(&f.0) as usize;
        if let Some(&i) = self.ids.get(&(ptr, neg)) {
            return Ok(i);
        }
        use Expr::*;
        let n = match f.0.as_ref() {
            Const(v) => Node::C(*v ^ neg),
            Atom(_, test, local) => {
                // Both polarities of a shared atom use one evaluation.
                let twin = self.ids.get(&(ptr, !neg)).map(|&i| self.nodes[i]);
                let atom = if let Some(Node::Lit(atom, _)) = twin {
                    atom
                } else {
                    self.atoms.push(self::Atom {
                        test: &**test,
                        local: *local,
                    });
                    self.atoms.len() - 1
                };
                Node::Lit(atom, neg)
            }
            Not(a) => return self.nnf(a, !neg, depth + 1),
            Next(a) => Node::X(self.nnf(a, neg, depth + 1)?),
            And(a, b) | Or(a, b) | Until(a, b) | Release(a, b) => {
                let l = self.nnf(a, neg, depth + 1)?;
                let r = self.nnf(b, neg, depth + 1)?;
                match f.0.as_ref() {
                    And(..) | Or(..) if matches!(f.0.as_ref(), And(..)) ^ neg => Node::Both(l, r),
                    And(..) | Or(..) => Node::Either(l, r),
                    _ if matches!(f.0.as_ref(), Until(..)) ^ neg => Node::U(l, r),
                    _ => Node::R(l, r),
                }
            }
        };
        let id = self.nodes.len();
        if matches!(n, Node::U(..)) {
            self.untils.push(id)
        }
        self.nodes.push(n);
        self.ids.insert((ptr, neg), id);
        Ok(id)
    }
}
#[derive(Clone, Default)]
struct Branch {
    todo: Vec<usize>,
    seen: Vec<bool>,
    /// Atoms left open, with the value this branch needs, in order.
    tests: Vec<(usize, bool)>,
    next: Vec<usize>,
    defer: Vec<bool>,
}
impl<S, A> Arena<'_, S, A> {
    /// For one letter, enumerate consistent successor obligations and postponed untils.
    pub(super) fn expand(
        &self,
        obligations: &[usize],
        letter: (&S, Option<&A>, &S),
        limits: &Limits,
        mut emit: impl FnMut(Vec<usize>, &[bool]) -> Result<(), Reason>,
    ) -> Result<(), Reason> {
        let value = |atom: usize| Some((self.atoms[atom].test)(letter.0, letter.1, letter.2));
        self.branches(obligations, limits, usize::MAX, value, |b| {
            emit(b.next, &b.defer)
        })
        .map(|_| ())
    }
    /// Expand obligations depth first. An atom without a value is left open in
    /// the branch. Returns false after more than max branches, live or dead.
    fn branches(
        &self,
        obligations: &[usize],
        limits: &Limits,
        max: usize,
        value: impl Fn(usize) -> Option<bool>,
        mut emit: impl FnMut(Branch) -> Result<(), Reason>,
    ) -> Result<bool, Reason> {
        let mut work = vec![Branch {
            todo: obligations.to_vec(),
            seen: vec![false; self.nodes.len()],
            defer: vec![false; self.nodes.len()],
            ..Branch::default()
        }];
        let mut count = 0;
        'branch: while let Some(mut b) = work.pop() {
            limits.poll()?;
            if count == max {
                return Ok(false);
            }
            count += 1;
            while let Some(i) = b.todo.pop() {
                if b.seen[i] {
                    continue;
                }
                b.seen[i] = true;
                use Node::*;
                match self.nodes[i] {
                    C(false) => continue 'branch,
                    C(true) => (),
                    Lit(atom, neg) => match value(atom) {
                        Some(v) if v == neg => continue 'branch,
                        Some(_) => (),
                        None => b.tests.push((atom, !neg)),
                    },
                    Both(l, r) => b.todo.extend([l, r]),
                    Either(l, r) => {
                        let mut alt = b.clone();
                        alt.todo.push(r);
                        work.push(alt);
                        b.todo.push(l)
                    }
                    X(a) => b.next.push(a),
                    U(l, r) => {
                        let mut later = b.clone();
                        later.todo.push(l);
                        later.next.push(i);
                        later.defer[i] = true;
                        work.push(later);
                        b.todo.push(r)
                    }
                    R(l, r) => {
                        b.todo.push(r);
                        let mut later = b.clone();
                        later.next.push(i);
                        work.push(later);
                        b.todo.push(l)
                    }
                }
            }
            b.next.sort_unstable();
            b.next.dedup();
            emit(b)?;
        }
        Ok(true)
    }
}

/// Branches of one obligation set for any letter. The expansion order does not
/// depend on the atoms, so filtering these yields the branches of a letter in
/// the order expand gives.
struct Plan(Vec<Outcome>);
#[derive(Clone)]
struct Outcome {
    tests: Vec<(usize, bool)>,
    next: u32,
    /// For each until of the arena, whether it is met or absent.
    met: Vec<bool>,
}
/// Obligation sets are few, while product edges are many. So number the sets,
/// expand each once and evaluate each atom at most once per state or step.
struct Planner<'a, 'b, S, A> {
    arena: &'b Arena<'a, S, A>,
    sets: Vec<Vec<usize>>,
    ids: HashMap<Vec<usize>, u32>,
    /// None is a set with too many branches to list without a letter.
    plans: Vec<Option<Option<Arc<Plan>>>>,
    /// Values of local atoms by state, then of the others at the current step.
    local: Vec<Option<bool>>,
    step: Vec<Option<bool>>,
}
impl<'a, 'b, S, A> Planner<'a, 'b, S, A> {
    const MAX: usize = 256;
    fn new(arena: &'b Arena<'a, S, A>, states: usize) -> Self {
        let local = arena.atoms.iter().any(|a| a.local);
        Self {
            arena,
            sets: vec![],
            ids: HashMap::new(),
            plans: vec![],
            local: vec![None; if local { states * arena.atoms.len() } else { 0 }],
            step: vec![None; arena.atoms.len()],
        }
    }
    fn number(&mut self, set: Vec<usize>) -> Result<u32, Reason> {
        if let Some(&i) = self.ids.get(&set) {
            return Ok(i);
        }
        let i = u32::try_from(self.sets.len()).map_err(|_| Reason::Product)?;
        self.sets.push(set.clone());
        self.plans.push(None);
        self.ids.insert(set, i);
        Ok(i)
    }
    fn outcome(&mut self, b: Branch) -> Result<Outcome, Reason> {
        Ok(Outcome {
            next: self.number(b.next)?,
            met: self.arena.untils.iter().map(|&u| !b.defer[u]).collect(),
            tests: b.tests,
        })
    }
    fn plan(&mut self, set: u32, limits: &Limits) -> Result<Option<Arc<Plan>>, Reason> {
        if let Some(plan) = &self.plans[set as usize] {
            return Ok(plan.clone());
        }
        let mut found = vec![];
        let obligations = &self.sets[set as usize];
        let complete = self.arena.branches(
            obligations,
            limits,
            Self::MAX,
            |_| None,
            |b| {
                found.push(b);
                Ok(())
            },
        )?;
        let plan = if complete {
            let all: Result<_, _> = found.into_iter().map(|b| self.outcome(b)).collect();
            Some(Arc::new(Plan(all?)))
        } else {
            None
        };
        self.plans[set as usize] = Some(plan.clone());
        Ok(plan)
    }
    /// Emit the successor sets of one step from state number s.
    fn successors(
        &mut self,
        set: u32,
        s: usize,
        letter: (&S, Option<&A>, &S),
        limits: &Limits,
        mut emit: impl FnMut(u32, &[bool]) -> Result<(), Reason>,
    ) -> Result<(), Reason> {
        limits.poll()?;
        let Some(plan) = self.plan(set, limits)? else {
            let (arena, obligations) = (self.arena, self.sets[set as usize].clone());
            return arena.expand(&obligations, letter, limits, |next, defer| {
                let met: Vec<_> = arena.untils.iter().map(|&u| !defer[u]).collect();
                emit(self.number(next)?, &met)
            });
        };
        self.step.fill(None);
        let n = self.arena.atoms.len();
        let (atoms, local, step) = (&self.arena.atoms, &mut self.local, &mut self.step);
        let mut value = |i: usize| {
            let atom = &atoms[i];
            let slot = if atom.local {
                &mut local[s * n + i]
            } else {
                &mut step[i]
            };
            *slot.get_or_insert_with(|| (atom.test)(letter.0, letter.1, letter.2))
        };
        for o in &plan.0 {
            if o.tests.iter().all(|&(atom, wanted)| value(atom) == wanted) {
                emit(o.next, &o.met)?;
            }
        }
        Ok(())
    }
}
pub(super) fn insert<K: Clone + Eq + Hash>(
    keys: &mut Vec<K>,
    ids: &mut HashMap<K, u32, impl BuildHasher>,
    key: K,
    l: &Limits,
) -> Result<u32, Reason> {
    if let Some(&i) = ids.get(&key) {
        return Ok(i);
    }
    if l.product_nodes.is_some_and(|n| keys.len() >= n) || keys.len() >= u32::MAX as usize - 2 {
        return Err(Reason::Product);
    }
    let i = keys.len() as u32;
    ids.insert(key.clone(), i);
    keys.push(key);
    Ok(i)
}
/// Receives accepting runs of the product.
type Found<'a> = dyn FnMut(tlx_live::Lasso) -> Result<(), Reason> + 'a;
/// Where the fairness classes hold on the graph.
type Valuation = Arc<(Live, Vec<Class>)>;
/// Fairness assumptions on a graph, for checking several formulas. The first
/// check evaluates the assumptions and finds whether any fair run exists. Later
/// checks reuse both, and give the verdicts `Graph::check` would.
pub struct Assuming<'g, 'm, M: Model> {
    pub(super) graph: &'g Graph<'m, M>,
    pub(super) fs: &'g [Fairness<M::State, M::Action>],
    tables: OnceCell<Result<lower::Tables, Reason>>,
    /// Set only by the verified kernel.
    feasible: OnceCell<Result<(), Reason>>,
    /// For the parallel search, once some fair run is known.
    parallel: OnceCell<Result<Valuation, Reason>>,
}
impl<M: Model> Assuming<'_, '_, M> {
    fn tables(&self) -> Result<&lower::Tables, Reason> {
        self.tables
            .get_or_init(|| self.graph.fair_tables(self.fs))
            .as_ref()
            .map_err(Clone::clone)
    }
    /// See [`Graph::check`].
    pub fn check(&self, p: &Formula<M::State, M::Action>) -> Verdict {
        let run = || {
            let f = self.graph.flatten(p)?;
            let t = self.tables()?;
            self.feasible
                .get_or_init(|| self.graph.feasible(t))
                .clone()?;
            let v = self.graph.refute(t, &f, &self.graph.product_limits())?;
            self.graph.confirm(v, p, self.fs)
        };
        run().unwrap_or_else(Verdict::Inconclusive)
    }
    /// See [`Graph::check_parallel`].
    pub fn check_parallel(&self, p: &Formula<M::State, M::Action>, workers: usize) -> Verdict {
        if workers == 1 {
            return self.check(p);
        }
        let known = |workers| {
            let find = || {
                let known = self.graph.valuation(self.tables()?);
                match self.feasible.get() {
                    Some(answer) => answer.clone()?,
                    None => self.graph.some_fair_run(&known.0, &known.1, workers)?,
                }
                Ok(Arc::new(known))
            };
            self.parallel.get_or_init(find).clone()
        };
        self.graph
            .product(p, self.fs, known, None, workers)
            .unwrap_or_else(Verdict::Inconclusive)
    }
}
impl<'m, M: Model> Graph<'m, M> {
    /// Research-only specialization. The kernel proof does not cover this path.
    /// A reachable bad state extends to an infinite run on a closed total graph.
    /// Fairness could exclude every extension, so always delegate fair queries.
    pub fn check_research(
        &self,
        p: &Formula<M::State, M::Action>,
        fs: &[Fairness<M::State, M::Action>],
    ) -> Verdict {
        if fs.is_empty()
            && let Expr::Release(a, b) = p.0.as_ref()
            && matches!(a.0.as_ref(), Expr::Const(false))
            && let Expr::Atom(_, test, true) = b.0.as_ref()
        {
            let v = self.invariant(|s| test(s, None, s));
            let Verdict::Violated(t) = v else { return v };
            let i = t.prefix.last().map_or(t.start, |&(s, k)| self.edges(s)[k].to);
            return self.finish_local(t, i, p);
        }
        self.check(p, fs)
    }

    /// Experimental universal query planner. The original kernel is the
    /// fallback for temporal bodies, nonempty fairness or large expressions.
    pub fn check_planned(
        &self,
        p: &Formula<M::State, M::Action>,
        fs: &[Fairness<M::State, M::Action>],
    ) -> Verdict {
        use Expr::*;
        if !fs.is_empty() {
            return self.check(p, fs);
        }
        let (body, all, negate) = match p.0.as_ref() {
            Release(a, b) if matches!(a.0.as_ref(), Const(false)) => {
                if matches!(b.0.as_ref(), Atom(_, _, true)) {
                    return self.check_research(p, fs);
                }
                (b, true, false)
            }
            Not(x) if matches!(x.0.as_ref(), Until(a, _) if matches!(a.0.as_ref(), Const(true))) => {
                let Until(_, b) = x.0.as_ref() else { unreachable!() };
                (b, true, true)
            }
            _ => (p, false, false),
        };

        // Bound expanded tree size as well as stack depth on shared DAGs.
        fn classify<S, A>(p: &Formula<S, A>, fuel: &mut usize) -> Option<bool> {
            *fuel = fuel.checked_sub(1)?;
            Some(match p.0.as_ref() {
                Const(_) => false,
                Atom(_, _, state) => !*state,
                Not(x) => classify(x, fuel)?,
                And(x,y) | Or(x,y) => classify(x, fuel)? | classify(y, fuel)?,
                _ => return None,
            })
        }
        fn eval<S, A>(p: &Formula<S, A>, s: &S, a: Option<&A>, t: &S) -> bool {
            match p.0.as_ref() {
                Const(x) => *x,
                Atom(_, f, _) => f(s, a, t),
                Not(x) => !eval(x,s,a,t),
                And(x,y) => eval(x,s,a,t) && eval(y,s,a,t),
                Or(x,y) => eval(x,s,a,t) || eval(y,s,a,t),
                _ => unreachable!(),
            }
        }
        let Some(steps) = classify(body, &mut 128) else {
            return self.check(p, fs);
        };
        let states = self.states();
        let n = if all { states.len() } else { self.initial().len() };
        for k in 0..n {
            if let Err(e) = self.limits.poll() {
                return Verdict::Inconclusive(e);
            }
            let i = if all { k } else { self.initial()[k] };
            let s = &states[i];
            if steps {
                for (slot, e) in self.edges(i).iter().enumerate() {
                    if eval(body, s, e.action.as_ref(), &states[e.to]) == negate {
                        let mut t = self.path(i);
                        t.prefix.push((i, slot));
                        return self.finish_local(t, e.to, p);
                    }
                }
            } else if eval(body, s, None, s) == negate {
                return self.finish_local(self.path(i), i, p);
            }
        }
        Verdict::Verified
    }

    fn finish_local(&self, mut t: Trace, mut i: usize, p: &Formula<M::State, M::Action>) -> Verdict {
        // Follow slot zero from the bad state. Record only the suffix so
        // the offending state remains on the trace even on a back edge.
        let mut seen = std::collections::HashMap::new();
        loop {
            if let Err(e) = self.limits.poll() {
                return Verdict::Inconclusive(e);
            }
            if let Some(start) = seen.insert(i, t.prefix.len()) {
                t.cycle = t.prefix.split_off(start);
                return self.confirm(Verdict::Violated(t), p, &[])
                    .unwrap_or_else(Verdict::Inconclusive);
            }
            t.prefix.push((i, 0));
            i = self.edges(i)[0].to;
        }
    }

    /// Universal LTL over all fair infinite runs. No fair behavior is explicitly inconclusive.
    /// The verdict comes from the kernel verified in `verification/`. All
    /// predicates are evaluated on the whole graph first.
    pub fn check(
        &self,
        p: &Formula<M::State, M::Action>,
        fs: &[Fairness<M::State, M::Action>],
    ) -> Verdict {
        let run = || {
            let f = self.flatten(p)?;
            let tables = self.fair_tables(fs)?;
            let v = self.verify(&tables, &f)?;
            self.confirm(v, p, fs)
        };
        run().unwrap_or_else(Verdict::Inconclusive)
    }
    /// Split reachable cyclic components among workers for fairness feasibility
    /// and negated product acceptance. One worker means [`Graph::check`]. The
    /// parallel search is not verified.
    pub fn check_parallel(
        &self,
        p: &Formula<M::State, M::Action>,
        fs: &[Fairness<M::State, M::Action>],
        workers: usize,
    ) -> Verdict {
        if workers == 1 {
            return self.check(p, fs);
        }
        self.product(p, fs, |workers| self.assume(fs, workers), None, workers)
            .unwrap_or_else(Verdict::Inconclusive)
    }
    /// Check several formulas under the same fairness assumptions, which are
    /// evaluated only once.
    pub fn assuming<'g>(&'g self, fs: &'g [Fairness<M::State, M::Action>]) -> Assuming<'g, 'm, M> {
        Assuming {
            graph: self,
            fs,
            tables: OnceCell::new(),
            feasible: OnceCell::new(),
            parallel: OnceCell::new(),
        }
    }
    fn assume(
        &self,
        fs: &[Fairness<M::State, M::Action>],
        workers: usize,
    ) -> Result<Valuation, Reason> {
        let (base, classes) = self.valuations(fs)?;
        self.some_fair_run(&base, &classes, workers)?;
        Ok(Arc::new((base, classes)))
    }
    fn some_fair_run(&self, base: &Live, classes: &[Class], workers: usize) -> Result<(), Reason> {
        if !classes.is_empty() && fair::acceptance(&self.limits, base, classes, workers)?.is_none()
        {
            return Err(Reason::NoFairBehavior);
        }
        Ok(())
    }
    /// Check and export the reachable negated product, including acceptance
    /// classes and projection. Opt-in because this retains a second copy. The
    /// verdict comes from the unverified search behind `check_parallel`, which
    /// makes this an independent cross-check of [`Graph::check`].
    pub fn product_evidence(
        &self,
        p: &Formula<M::State, M::Action>,
        fs: &[Fairness<M::State, M::Action>],
    ) -> Result<(Verdict, serde_json::Value), Reason> {
        let mut snapshot = serde_json::Value::Null;
        let known = |workers| self.assume(fs, workers);
        let verdict = self.product(p, fs, known, Some(&mut snapshot), 1)?;
        Ok((verdict, snapshot))
    }
    fn product(
        &self,
        p: &Formula<M::State, M::Action>,
        fs: &[Fairness<M::State, M::Action>],
        assume: impl FnOnce(usize) -> Result<Valuation, Reason>,
        snapshot: Option<&mut serde_json::Value>,
        workers: usize,
    ) -> Result<Verdict, Reason> {
        if workers == 0 {
            return Err(Reason::Invalid("zero workers".into()));
        }
        let mut first = None;
        self.accepting(
            p,
            fs,
            || assume(workers),
            snapshot,
            |live, classes, found| match fair::acceptance(&self.limits, live, classes, workers)? {
                Some(l) => found(l),
                None => Ok(()),
            },
            &mut |t| {
                first = Some(t);
                Ok(())
            },
        )?;
        Ok(first.map_or(Verdict::Verified, Verdict::Violated))
    }
    /// One violation, where there is any, for each component of the product.
    pub(super) fn each_violation(
        &self,
        p: &Formula<M::State, M::Action>,
        fs: &[Fairness<M::State, M::Action>],
        workers: usize,
        found: &mut dyn FnMut(Trace) -> Result<(), Reason>,
    ) -> Result<(), Reason> {
        if workers == 0 {
            return Err(Reason::Invalid("zero workers".into()));
        }
        // Whether any run is fair matters only if no violation is found.
        let assume = || self.valuations(fs).map(Arc::new);
        let search = |live: &Live, classes: &[Class], found: &mut Found| {
            fair::each_component(&self.limits, live, classes, workers, found)
        };
        self.accepting(p, fs, assume, None, search, found)
    }
    /// Build the product with the negated formula and pass on, as traces of the
    /// graph, the accepting runs that `search` finds. All are checked.
    fn accepting(
        &self,
        p: &Formula<M::State, M::Action>,
        fs: &[Fairness<M::State, M::Action>],
        assume: impl FnOnce() -> Result<Valuation, Reason>,
        snapshot: Option<&mut serde_json::Value>,
        search: impl FnOnce(&Live, &[Class], &mut Found) -> Result<(), Reason>,
        found: &mut dyn FnMut(Trace) -> Result<(), Reason>,
    ) -> Result<(), Reason> {
        let (a, root) = Arena::negated(p)?;
        let known = assume()?;
        let base = &known.0;
        let mut classes = known.1.clone();
        let offset = classes.len();
        if offset + a.untils.len() >= u32::MAX as usize {
            return Err(Reason::Product);
        }
        // Each generalized Büchi set is a weak requirement enabled everywhere.
        for i in offset..offset + a.untils.len() {
            classes.push(Class {
                enabled: i as u32,
                taken: i as u32,
                strong: false,
            })
        }
        let mut live = Live::default();
        let mut planner = Planner::new(&a, self.states.len());
        let first = planner.number(vec![root])?;
        // A node is a state and the number of an obligation set.
        let mut ids = HashMap::with_hasher(ahash::RandomState::new());
        let mut keys: Vec<(u32, u32)> = vec![];
        // The slot in self.out behind each edge.
        let mut slots: Vec<Vec<u32>> = vec![];
        for &s in &self.roots {
            let key = (s as u32, first);
            live.init
                .push(insert(&mut keys, &mut ids, key, &self.limits)?)
        }
        let mut i = 0;
        let mut count = 0usize;
        while i < keys.len() {
            self.limits.poll()?;
            let (state, set) = keys[i];
            let s = state as usize;
            let mut enabled = base.state_bits[s].clone();
            for j in offset..classes.len() {
                enabled.set(j as u32, true)
            }
            live.state_bits.push(enabled);
            let mut edges = Vec::with_capacity(self.out[s].len());
            let mut row = Vec::with_capacity(self.out[s].len());
            for (k, e) in self.out[s].iter().enumerate() {
                planner.successors(
                    set,
                    s,
                    (&self.states[s], e.action.as_ref(), &self.states[e.to]),
                    &self.limits,
                    |next, met| {
                        if self.limits.product_edges.is_some_and(|n| count >= n)
                            || edges.len() >= u32::MAX as usize - 1
                        {
                            return Err(Reason::Product);
                        }
                        let target =
                            insert(&mut keys, &mut ids, (e.to as u32, next), &self.limits)?;
                        let mut bits: Bits = base.edges[s][k].1.clone();
                        for (j, &met) in met.iter().enumerate() {
                            bits.set((offset + j) as u32, met)
                        }
                        edges.push((target, bits));
                        row.push(k as u32);
                        count += 1;
                        Ok(())
                    },
                )?
            }
            live.edges.push(edges);
            slots.push(row);
            i += 1;
        }
        drop(ids);
        if let Some(snapshot) = snapshot {
            use serde_json::json;
            let mut rows = vec![];
            for (i, row) in live.edges.iter().enumerate() {
                self.limits.poll()?;
                let enabled: Vec<_> = classes
                    .iter()
                    .map(|c| live.state_bits[i].get(c.enabled))
                    .collect();
                let edges: Vec<_> = row
                    .iter()
                    .enumerate()
                    .map(|(k, (dst, bits))| {
                        let taken: Vec<_> = classes.iter().map(|c| bits.get(c.taken)).collect();
                        json!({"to":dst,"slot":slots[i][k],"taken":taken})
                    })
                    .collect();
                rows.push(json!({"state":keys[i].0,"obligations":planner.sets[keys[i].1 as usize],"enabled":enabled,"edges":edges}));
            }
            let strong: Vec<_> = classes.iter().map(|c| c.strong).collect();
            *snapshot = json!({"schema":"stateright.product/1","initial":live.init,"strong":strong,
                "user_classes":offset,"until":a.untils,"rows":rows});
        }
        drop(planner);
        drop(known);
        let map = |part: Vec<(u32, u32)>| {
            part.into_iter()
                .map(|(i, k)| {
                    (
                        keys[i as usize].0 as usize,
                        slots[i as usize][k as usize] as usize,
                    )
                })
                .collect::<Vec<Hop>>()
        };
        search(&live, &classes, &mut |l| {
            let prefix = map(l.prefix);
            let cycle = map(l.cycle);
            let start = prefix
                .first()
                .or(cycle.first())
                .ok_or_else(|| Reason::Internal("empty product lasso".into()))?
                .0;
            let t = Trace {
                start,
                prefix,
                cycle,
            };
            if !self.fair(&t, fs) || self.holds(&t, p) != Some(false) {
                return Err(Reason::Internal(
                    "counterexample failed semantic check".into(),
                ));
            }
            found(t)
        })
    }
}
