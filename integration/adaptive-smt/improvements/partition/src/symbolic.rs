//! Reachability over nodes (explicit valuation, SET of data valuations).
//!
//! A set is a formula over the symbolic state variables. Successor sets are
//! existential images, so previous data and payload must be projected out. Every
//! projection step is an equivalence: solve equations, split on if-then-else,
//! split words into bits, expand few remaining bits, Z3's qe2 with a time limit.
//! What survives all of these stays an explicit quantifier and goes to Z3's
//! quantified bit-vector solver. Matching is exact, never approximate.
use crate::model::{Model, Vars, Word, N};
use crate::{Stats, Verdict};
use std::collections::{HashMap, HashSet, VecDeque};
use std::time::{Duration, Instant};
use z3::ast::{exists_const, Ast, Bool, Dynamic, BV};
use z3::{AstKind, DeclKind, FuncDecl, Goal, Params, SatResult, Solver, Sort, Tactic};

/// A 32-bit word whose known-zero high bits are left out, so that solver terms
/// stay as narrow as the values they hold.
#[derive(Clone)]
struct Term(BV);
fn resize(x: &BV, w: u32) -> BV {
    match x.get_size() {
        have if have < w => x.zero_ext(w - have),
        have if have > w => x.extract(w - 1, 0),
        _ => x.clone(),
    }
}
fn flag(b: Bool) -> Term {
    Term(b.ite(&numeral(1, 1), &numeral(0, 1)))
}
impl Term {
    /// Both operands at their common width plus `extra`.
    fn pair(&self, b: &Self, extra: u32) -> (BV, BV) {
        let w = (self.0.get_size().max(b.0.get_size()) + extra).min(32);
        (resize(&self.0, w), resize(&b.0, w))
    }
}
impl Word for Term {
    fn num(x: u32) -> Self {
        Term(numeral(x, (32 - x.leading_zeros()).max(1)))
    }
    fn and(&self, b: &Self) -> Self {
        let w = self.0.get_size().min(b.0.get_size());
        Term(resize(&self.0, w).bvand(resize(&b.0, w)))
    }
    fn or(&self, b: &Self) -> Self {
        let (a, b) = self.pair(b, 0);
        Term(a.bvor(b))
    }
    fn xor(&self, b: &Self) -> Self {
        let (a, b) = self.pair(b, 0);
        Term(a.bvxor(b))
    }
    fn add(&self, b: &Self) -> Self {
        let (a, b) = self.pair(b, 1);
        Term(a.bvadd(b))
    }
    fn sub(&self, b: &Self) -> Self {
        let (a, b) = self.pair(b, 32);
        Term(a.bvsub(b))
    }
    fn shl(&self, by: u32) -> Self {
        let x = self.0.concat(numeral(0, by));
        Term(resize(&x, x.get_size().min(32)))
    }
    fn shr(&self, by: u32) -> Self {
        // The shift amount itself would be truncated to a narrow operand's width.
        if by >= self.0.get_size() {
            return Self::num(0);
        }
        Term(self.0.bvlshr(numeral(by, self.0.get_size())))
    }
    fn lt(&self, b: &Self) -> Self {
        let (a, b) = self.pair(b, 0);
        flag(a.bvult(b))
    }
    fn eq(&self, b: &Self) -> Self {
        let (a, b) = self.pair(b, 0);
        flag(a.eq(b))
    }
    fn ite(&self, yes: &Self, no: &Self) -> Self {
        let (a, b) = yes.pair(no, 0);
        Term(self.holds().ite(&a, &b))
    }
}
impl Term {
    fn holds(&self) -> Bool {
        self.0.eq(numeral(1, self.0.get_size()))
    }
}

struct Op {
    guard: Bool,
    next: Vec<BV>,
    bad: Bool,
    input: Option<BV>,
}
struct Part {
    set: Bool,
    from: Option<(usize, usize)>,
}
struct Node {
    explicit: Vars<u32>,
    parts: Vec<Part>,
}
#[derive(Default)]
struct Reached {
    parts: Vec<Bool>,
    full: bool,
    pending: Option<usize>,
}
pub struct Engine<'a> {
    m: &'a Model,
    mask: u32,
    state: Vec<BV>,
    /// Next values, written as function applications so that solve-eqs, which
    /// eliminates constants, keeps them.
    fresh: Vec<BV>,
    ops: Vec<Op>,
    ground: Solver,
    quantified: Solver,
    eliminate: Tactic,
    qe2: Tactic,
    pub stats: Stats,
}

fn numeral(x: u32, w: u32) -> BV {
    BV::from_u64(x as u64, w)
}
fn is_true(b: &Bool) -> bool {
    b.as_bool() == Some(true)
}
fn is_false(b: &Bool) -> bool {
    b.as_bool() == Some(false)
}

impl<'a> Engine<'a> {
    pub fn new(m: &'a Model, mask: u32) -> Self {
        let state: Vec<_> = m.vars.iter().map(|v| BV::new_const(v.name, v.width)).collect();
        let fresh = m.vars.iter().map(|v| {
            let f =
                FuncDecl::new(format!("{}'", v.name), &[&Sort::int()], &Sort::bitvector(v.width));
            f.apply(&[&z3::ast::Int::from_i64(0)]).as_bv().unwrap()
        });
        let ops = m.ops.iter().enumerate().map(|(k, &w)| {
            let input = (w > 0).then(|| BV::new_const("input", w));
            let i = input.as_ref().map_or(Term::num(0), |x| Term(x.clone()));
            let s = m.step(k, &i, &Self::words(&state));
            Op {
                guard: s.guard.holds().simplify(),
                next: (0..m.vars.len())
                    .map(|v| resize(&s.next[v].0, m.vars[v].width).simplify())
                    .collect(),
                bad: s.bad.holds().simplify(),
                input,
            }
        });
        let logic = std::env::var("PARTITION_LOGIC").unwrap_or("QF_BV".into());
        Engine {
            fresh: fresh.collect(),
            ops: ops.collect(),
            state,
            m,
            mask,
            ground: Solver::new_for_logic(logic).unwrap(),
            quantified: Solver::new(),
            eliminate: Tactic::new("simplify")
                .and_then(&Tactic::new("propagate-values"))
                .and_then(&Tactic::new("solve-eqs"))
                .and_then(&Tactic::new("simplify")),
            qe2: Tactic::new("qe2").try_for(Duration::from_millis(100)),
            stats: Stats::default(),
        }
    }
    fn words(state: &[BV]) -> Vars<Term> {
        std::array::from_fn(|v| state.get(v).map_or(Term::num(0), |x| Term(x.clone())))
    }
    fn explicit(&self, v: usize) -> bool {
        self.mask >> v & 1 == 1
    }
    fn vars(&self, explicit: bool) -> Vec<usize> {
        (0..self.state.len()).filter(|&v| self.explicit(v) == explicit).collect()
    }
    /// Replace explicit state variables by their values.
    fn fix<T: Ast>(&self, t: &T, e: &Vars<u32>) -> T {
        let vals: Vec<_> =
            self.vars(true).iter().map(|&v| (v, numeral(e[v], self.m.vars[v].width))).collect();
        let pairs: Vec<_> = vals.iter().map(|(v, x)| (&self.state[*v], x)).collect();
        t.substitute(&pairs).simplify()
    }

    fn check(&mut self, f: &[Bool]) -> SatResult {
        if f.iter().any(is_false) {
            return SatResult::Unsat;
        }
        let t = Instant::now();
        let quantified = f.iter().any(has_quantifier);
        let s = if quantified { &self.quantified } else { &self.ground };
        s.push();
        f.iter().for_each(|x| s.assert(x));
        let r = s.check();
        self.stats.queries += 1;
        self.stats.quantified += quantified as u64;
        self.stats.solve += t.elapsed();
        r
    }
    fn done(&self, f: &[Bool]) {
        if !f.iter().any(is_false) {
            if f.iter().any(has_quantifier) {
                self.quantified.pop(1)
            } else {
                self.ground.pop(1)
            }
        }
    }
    fn sat(&mut self, f: &[Bool]) -> Option<bool> {
        let r = self.check(f);
        self.done(f);
        match r {
            SatResult::Sat => Some(true),
            SatResult::Unsat => Some(false),
            SatResult::Unknown => None,
        }
    }
    /// Values of `terms` in some model of `f`.
    fn values(&mut self, f: &[Bool], terms: &[BV]) -> Option<Option<Vec<u32>>> {
        let r = self.check(f);
        let out = match r {
            SatResult::Sat => {
                let s = if f.iter().any(has_quantifier) { &self.quantified } else { &self.ground };
                let model = s.get_model().unwrap();
                let val = |t: &BV| model.eval(t, true).unwrap().as_u64().unwrap() as u32;
                Some(Some(terms.iter().map(val).collect()))
            }
            SatResult::Unsat => Some(None),
            SatResult::Unknown => None,
        };
        self.done(f);
        out
    }

    /// Existentially project all state constants and the input out of `f`.
    /// The result speaks about the current-state names again.
    fn project(&mut self, f: Vec<Bool>) -> Bool {
        let t = Instant::now();
        let mut out = vec![];
        if let Some(sets) = f[0].is_app().then(|| disjuncts(&f[0])).filter(|x| x.len() > 1) {
            // Projection distributes over union, which exposes more equations.
            for set in sets {
                let rest = f[1..].iter().cloned();
                self.project_one([set].into_iter().chain(rest).collect(), &mut out);
            }
        } else {
            self.project_one(f, &mut out);
        }
        let pairs: Vec<_> = self.fresh.iter().zip(&self.state).collect();
        let r = Bool::or(&out).substitute(&pairs).simplify();
        self.stats.projections += 1;
        self.stats.project += t.elapsed();
        r
    }
    fn project_one(&mut self, f: Vec<Bool>, out: &mut Vec<Bool>) {
        if f.iter().any(has_quantifier) {
            // Constants below a quantifier are invisible to `scan`.
            let mut all: Vec<_> = self.vars(false).iter().map(|&v| self.state[v].clone()).collect();
            all.extend(self.ops.iter().filter_map(|o| o.input.clone()));
            self.leftover(&Bool::and(&f), &all, out);
        } else {
            self.eliminate(f, 0, out);
        }
    }
    fn eliminate(&mut self, f: Vec<Bool>, splits: u32, out: &mut Vec<Bool>) {
        let f = Bool::and(&self.solve_eqs(&f));
        let (free, ites) = scan(&f);
        if free.is_empty() || is_false(&f) {
            return out.push(f);
        }
        if let (Some(ite), true) = (ites.first(), splits < 6) {
            let c = ite.nth_child(0).unwrap().as_bool().unwrap();
            for (k, lit) in [c.clone(), c.not()].into_iter().enumerate() {
                let g = f.substitute(&[(ite, &ite.nth_child(k + 1).unwrap())]);
                self.eliminate(vec![g, lit], splits + 1, out);
            }
            return;
        }
        // Words into bits, so that byte writes and masks become equations.
        let mut bits = vec![];
        let words: Vec<_> = free
            .iter()
            .map(|x| {
                let mine: Vec<_> =
                    (0..x.get_size()).map(|k| BV::new_const(format!("{x}.{k}"), 1)).collect();
                let word = mine[1..].iter().fold(mine[0].clone(), |a, b| b.concat(&a));
                bits.extend(mine);
                word
            })
            .collect();
        let pairs: Vec<_> = free.iter().zip(&words).collect();
        let mut p = Params::new();
        p.set_bool("split_concat_eq", true);
        let goal = Goal::new(false, false, false);
        goal.assert(&f.substitute(&pairs));
        let split = Tactic::new("simplify").apply(&goal, Some(&p)).unwrap();
        let split: Vec<_> = split.list_subgoals().flat_map(|g| g.get_formulas()).collect();
        let g = Bool::and(&self.solve_eqs(&split));
        let (left, _) = scan(&g);
        let count: u32 = left.iter().map(BV::get_size).sum();
        if count <= 5 {
            for k in 0..1u32 << count {
                let vals: Vec<_> = (0..left.len()).map(|b| numeral(k >> b & 1, 1)).collect();
                let pairs: Vec<_> = left.iter().zip(&vals).collect();
                out.push(g.substitute(&pairs).simplify());
            }
            return;
        }
        self.leftover(&f, &free, out);
    }
    fn leftover(&mut self, f: &Bool, free: &[BV], out: &mut Vec<Bool>) {
        let bound: Vec<&dyn Ast> = free.iter().map(|x| x as &dyn Ast).collect();
        let q = exists_const(&bound, &[], f);
        // qe2 rejects function symbols, so give the kept values plain names.
        let plain: Vec<_> =
            self.fresh.iter().map(|x| BV::new_const(format!("keep {x}"), x.get_size())).collect();
        let goal = Goal::new(false, false, false);
        goal.assert(&q.substitute(&self.fresh.iter().zip(&plain).collect::<Vec<_>>()));
        if let Ok(r) = self.qe2.apply(&goal, None) {
            let r: Vec<_> = r.list_subgoals().map(|g| Bool::and(&g.get_formulas())).collect();
            let r = Bool::or(&r).simplify();
            if !has_quantifier(&r) {
                self.stats.qe2 += 1;
                return out.push(r.substitute(&plain.iter().zip(&self.fresh).collect::<Vec<_>>()));
            }
        }
        self.stats.residual += 1;
        out.push(q);
    }
    fn solve_eqs(&self, f: &[Bool]) -> Vec<Bool> {
        let goal = Goal::new(false, false, false);
        f.iter().for_each(|x| goal.assert(x));
        let r = self.eliminate.apply(&goal, None).expect("solve-eqs");
        let goals: Vec<_> = r.list_subgoals().map(|g| Bool::and(&g.get_formulas())).collect();
        vec![Bool::or(&goals)]
    }

    /// Explore to a fixpoint. `Safe` is therefore an unbounded verdict.
    pub fn run(&mut self) -> (Verdict, Vec<(Vars<u32>, Bool)>) {
        let mut nodes: Vec<Node> = vec![];
        let mut reached: HashMap<Vars<u32>, Reached> = HashMap::new();
        let mut queue = VecDeque::new();
        let start = Bool::and(
            &self
                .vars(false)
                .iter()
                .map(|&v| self.state[v].eq(numeral(self.m.init[v], self.m.vars[v].width)))
                .collect::<Vec<_>>(),
        );
        let mut successors = vec![(self.only_explicit(&self.m.init), start, None)];
        loop {
            let pieces: Vec<_> = successors
                .drain(..)
                .flat_map(|(e, set, from)| disjuncts(&set).into_iter().map(move |s| (e, s, from)))
                .collect();
            for (e, set, from) in pieces {
                match self.insert(e, set, from, &mut nodes, &mut reached, &mut queue) {
                    None => return (Verdict::Unknown("solver"), vec![]),
                    Some(true) => return (self.witness(&nodes, nodes.len(), None), vec![]),
                    Some(false) => {}
                }
            }
            let Some(at) = queue.pop_front() else { break };
            let e = nodes[at].explicit;
            reached.get_mut(&e).unwrap().pending = None;
            let set = Bool::or(&nodes[at].parts.iter().map(|p| p.set.clone()).collect::<Vec<_>>());
            for op in 0..self.ops.len() {
                let bad = self.fix(&self.ops[op].bad, &e);
                let pre = vec![set.clone(), self.fix(&self.ops[op].guard, &e)];
                if !is_false(&bad) {
                    let mut f = pre.clone();
                    f.push(bad);
                    match self.sat(&f) {
                        None => return (Verdict::Unknown("solver"), vec![]),
                        Some(true) => return (self.witness(&nodes, at, Some(op)), vec![]),
                        Some(false) => {}
                    }
                }
                match self.successors(&e, op, pre) {
                    None => return (Verdict::Unknown("solver"), vec![]),
                    Some(list) => {
                        successors.extend(list.into_iter().map(|(e, s)| (e, s, Some((at, op)))))
                    }
                }
            }
        }
        self.stats.nodes = nodes.len() as u64;
        self.stats.states = reached.len() as u64;
        let sets = reached.into_iter().map(|(e, r)| (e, Bool::or(&r.parts))).collect();
        (Verdict::Safe, sets)
    }
    fn only_explicit(&self, s: &Vars<u32>) -> Vars<u32> {
        std::array::from_fn(|v| if self.explicit(v) { s[v] } else { 0 })
    }

    /// All explicit successor valuations, each with its data image.
    fn successors(
        &mut self,
        e: &Vars<u32>,
        op: usize,
        pre: Vec<Bool>,
    ) -> Option<Vec<(Vars<u32>, Bool)>> {
        if pre.iter().any(is_false) {
            return Some(vec![]);
        }
        let next: Vec<_> = self.ops[op].next.clone().iter().map(|t| self.fix(t, e)).collect();
        let link: Vec<_> = self.vars(false).iter().map(|&v| self.fresh[v].eq(&next[v])).collect();
        let vary: Vec<usize> =
            self.vars(true).into_iter().filter(|&v| next[v].as_u64().is_none()).collect();
        let mut to: Vars<u32> = std::array::from_fn(|v| {
            if self.explicit(v) {
                next[v].as_u64().unwrap_or(0) as u32
            } else {
                0
            }
        });
        let mut found = vec![];
        if vary.is_empty() {
            // The only candidate. Emptiness is decided by the matching query.
            let f = pre.into_iter().chain(link).collect();
            return Some(vec![(to, self.project(f))]);
        }
        let terms: Vec<_> = vary.iter().map(|&v| next[v].clone()).collect();
        let mut blocked = pre.clone();
        // All-SAT over the explicit next values.
        while let Some(vals) = self.values(&blocked, &terms)? {
            let mut f = pre.clone();
            for (k, &v) in vary.iter().enumerate() {
                to[v] = vals[k];
                f.push(terms[k].eq(numeral(vals[k], self.m.vars[v].width)));
            }
            blocked.push(Bool::and(&f[pre.len()..]).not());
            f.extend(link.iter().cloned());
            found.push((to, self.project(f)));
        }
        Some(found)
    }

    /// State matching. Returns Some(true) if the new set violates the invariant.
    fn insert(
        &mut self,
        e: Vars<u32>,
        set: Bool,
        from: Option<(usize, usize)>,
        nodes: &mut Vec<Node>,
        reached: &mut HashMap<Vars<u32>, Reached>,
        queue: &mut VecDeque<usize>,
    ) -> Option<bool> {
        if is_false(&set) {
            return Some(false);
        }
        let r = reached.entry(e).or_default();
        if r.full || r.parts.iter().any(|p| p.ast_eq(&set)) {
            return Some(false);
        }
        let mut f = vec![set.clone()];
        f.extend(r.parts.iter().map(Bool::not));
        // Syntactically true sets need no query when nothing is stored yet.
        if !(is_true(&set) && r.parts.is_empty()) && !self.sat(&f)? {
            if r.parts.is_empty() {
                reached.remove(&e);
            }
            return Some(false);
        }
        r.parts.push(set.clone());
        r.full = is_true(&set);
        if !r.full && r.parts.len().is_power_of_two() {
            let holes: Vec<_> = r.parts.iter().map(Bool::not).collect();
            if !self.sat(&holes)? {
                r.full = true;
                r.parts = vec![Bool::from_bool(true)];
            }
        }
        let part = Part { set: set.clone(), from };
        let bad = self.m.bad(&Self::words(&self.state)).holds();
        let bad = self.fix(&bad, &e);
        if self.sat(&[set, bad])? {
            nodes.push(Node { explicit: e, parts: vec![part] });
            return Some(true);
        }
        match r.pending {
            Some(k) => nodes[k].parts.push(part),
            None => {
                r.pending = Some(nodes.len());
                queue.push_back(nodes.len());
                nodes.push(Node { explicit: e, parts: vec![part] });
            }
        }
        Some(false)
    }

    /// Walk backwards one concrete state at a time. Parts whose parent merged
    /// several sets are tried in turn, always against exact formulas. If the
    /// last edge is given, `at` is its source, otherwise the last node is bad.
    fn witness(&mut self, nodes: &[Node], at: usize, edge: Option<usize>) -> Verdict {
        let mut path = vec![];
        let mut at = if edge.is_none() { at - 1 } else { at };
        let set = Bool::or(&nodes[at].parts.iter().map(|p| p.set.clone()).collect::<Vec<_>>());
        let mut terms = self.state.clone();
        let mut f = vec![set];
        let bad = match edge {
            Some(op) => {
                terms.extend(self.ops[op].input.clone());
                f.push(self.fix(&self.ops[op].guard, &nodes[at].explicit));
                self.ops[op].bad.clone()
            }
            None => self.m.bad(&Self::words(&self.state)).holds(),
        };
        f.push(self.fix(&bad, &nodes[at].explicit));
        let Some(Some(vals)) = self.values(&f, &terms) else {
            return Verdict::Unknown("witness");
        };
        if let Some(op) = edge {
            path.push((op, vals.get(self.state.len()).copied().unwrap_or(0)));
        }
        let mut target = self.merge(&nodes[at].explicit, &vals);
        loop {
            let mut stepped = false;
            for p in &nodes[at].parts {
                let point = self.pin(&self.state, &target, false);
                let Some(inside) = self.sat(&[p.set.clone(), point]) else {
                    return Verdict::Unknown("witness");
                };
                if !inside {
                    continue;
                }
                let Some((parent, op)) = p.from else {
                    path.reverse();
                    return Verdict::Violation(path);
                };
                let from = nodes[parent].explicit;
                let sets: Vec<_> = nodes[parent].parts.iter().map(|p| p.set.clone()).collect();
                let next: Vec<_> = self.ops[op].next.iter().map(|t| self.fix(t, &from)).collect();
                let f = [
                    Bool::or(&sets),
                    self.fix(&self.ops[op].guard, &from),
                    self.pin(&next, &target, true),
                ];
                let mut terms = self.state.clone();
                terms.extend(self.ops[op].input.clone());
                let Some(Some(vals)) = self.values(&f, &terms) else {
                    return Verdict::Unknown("witness");
                };
                path.push((op, vals.get(self.state.len()).copied().unwrap_or(0)));
                target = self.merge(&from, &vals);
                at = parent;
                stepped = true;
                break;
            }
            assert!(stepped, "witness state is in no part of its node");
        }
    }
    fn merge(&self, e: &Vars<u32>, vals: &[u32]) -> Vars<u32> {
        std::array::from_fn(
            |v| {
                if self.explicit(v) || v >= self.state.len() {
                    e[v]
                } else {
                    vals[v]
                }
            },
        )
    }
    fn pin(&self, terms: &[BV], s: &Vars<u32>, all: bool) -> Bool {
        let vs = (0..self.state.len()).filter(|&v| all || !self.explicit(v));
        Bool::and(&vs.map(|v| terms[v].eq(numeral(s[v], self.m.vars[v].width))).collect::<Vec<_>>())
    }

    /// Concretize the reachable set by all-SAT. For validation only.
    pub fn concretize(&self, sets: Vec<(Vars<u32>, Bool)>) -> Vec<Vars<u32>> {
        let mut all = vec![];
        for (e, set) in sets {
            let solver = Solver::new();
            solver.push();
            solver.assert(&set);
            while solver.check() == SatResult::Sat {
                let model = solver.get_model().unwrap();
                let val = |t: &BV| model.eval(t, true).unwrap().as_u64().unwrap() as u32;
                let s = self.merge(&e, &self.state.iter().map(val).collect::<Vec<_>>());
                solver.assert(self.pin(&self.state, &s, false).not());
                all.push(s);
            }
            assert_eq!(solver.check(), SatResult::Unsat);
        }
        all
    }
    /// Evaluate the symbolic step on constants, for the differential test.
    pub fn constant_step(&self, op: usize, i: u32, s: &Vars<u32>) -> (bool, Vars<u32>, bool) {
        let o = &self.ops[op];
        let mut from: Vec<&BV> = self.state.iter().collect();
        let mut to: Vec<_> =
            (0..self.state.len()).map(|v| numeral(s[v], self.m.vars[v].width)).collect();
        if let Some(x) = &o.input {
            from.push(x);
            to.push(numeral(i, x.get_size()));
        }
        let pairs: Vec<_> = from.into_iter().zip(&to).collect();
        let b = |x: &Bool| x.substitute(&pairs).simplify().as_bool().unwrap();
        let n = |v: usize| o.next[v].substitute(&pairs).simplify().as_u64().unwrap() as u32;
        (
            b(&o.guard),
            std::array::from_fn(|v| if v < self.state.len() { n(v) } else { 0 }),
            b(&o.bad),
        )
    }
    /// The static rule. Explicit iff at most three bits wide, or the next value
    /// never depends, through any chain of updates, on an action payload.
    pub fn heuristic(&self) -> u32 {
        let n = self.state.len();
        let mut tainted = HashSet::from(["input".to_string()]);
        for _ in 0..n {
            for v in 0..n {
                let mut names = HashSet::new();
                self.ops.iter().for_each(|o| names.extend(constants(&o.next[v])));
                if names.iter().any(|x| tainted.contains(x)) {
                    tainted.insert(self.m.vars[v].name.to_string());
                }
            }
        }
        (0..n)
            .filter(|&v| self.m.vars[v].width <= 3 || !tainted.contains(self.m.vars[v].name))
            .map(|v| 1 << v)
            .sum()
    }
}

fn disjuncts(f: &Bool) -> Vec<Bool> {
    if f.is_app() && f.decl().kind() == DeclKind::OR {
        f.children().iter().map(|c| c.as_bool().unwrap()).collect()
    } else {
        vec![f.clone()]
    }
}
/// Visit every distinct subterm once.
fn walk(root: Dynamic, mut visit: impl FnMut(&Dynamic)) {
    let mut seen = HashSet::new();
    let mut stack = vec![root];
    while let Some(t) = stack.pop() {
        if seen.insert(t.clone()) {
            visit(&t);
            if t.is_app() {
                stack.extend(t.children());
            }
        }
    }
}
fn has_quantifier(f: &Bool) -> bool {
    let mut q = false;
    walk(Dynamic::from_ast(f), |t| q |= t.kind() == AstKind::Quantifier);
    q
}
fn is_constant(t: &Dynamic) -> bool {
    t.kind() == AstKind::App && t.is_const() && t.decl().kind() == DeclKind::UNINTERPRETED
}
fn constants(t: &impl Ast) -> HashSet<String> {
    let mut names = HashSet::new();
    walk(Dynamic::from_ast(t), |t| {
        if is_constant(t) {
            names.insert(t.decl().name());
        }
    });
    names
}
/// Free bit-vector constants, and the if-then-else terms over bit-vectors.
fn scan(f: &Bool) -> (Vec<BV>, Vec<Dynamic>) {
    let (mut free, mut ites) = (vec![], vec![]);
    walk(Dynamic::from_ast(f), |t| {
        if t.is_app() && t.as_bv().is_some() {
            if is_constant(t) {
                free.push(t.as_bv().unwrap());
            } else if t.decl().kind() == DeclKind::ITE {
                ites.push(t.clone());
            }
        }
    });
    (free, ites)
}
const _: () = assert!(N <= 32);

#[test]
fn shifting_out_every_bit_gives_zero() {
    for by in 1..9 {
        let x = Term(numeral(1, 1)).shr(by);
        assert_eq!(x.0.simplify().as_u64(), Some(0), "1 >> {by}");
    }
}
