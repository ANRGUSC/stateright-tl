//! In-process incremental bounded model checking over the same step functions.
use crate::bfs::{witness, Verdict};
use crate::models::{Proto, Word};
use std::cell::{Cell, RefCell};
use std::sync::Mutex;
use std::time::{Duration, Instant};
use z3::ast::{Ast, Bool, BV};
use z3::{Params, SatResult, Solver};

// Copyable handles into a per-step arena, so model code is identical for u32.
#[derive(Clone, Copy)]
pub struct Sym(usize);
thread_local! {
    static WIDTH: Cell<u32> = const { Cell::new(0) };
    static TERMS: RefCell<Vec<BV>> = const { RefCell::new(Vec::new()) };
    static GUARDS: RefCell<Vec<Bool>> = const { RefCell::new(Vec::new()) };
}
impl Sym {
    fn new(x: BV) -> Self {
        TERMS.with_borrow_mut(|t| {
            t.push(x);
            Self(t.len() - 1)
        })
    }
    #[cfg(test)]
    pub fn input(x: BV) -> Self {
        Self::new(x)
    }
    fn get(self) -> BV {
        TERMS.with_borrow(|t| t[self.0].clone())
    }
    fn guard(x: Bool) {
        GUARDS.with_borrow_mut(|g| g.push(x))
    }
}
impl Word for Sym {
    fn num(x: u64) -> Self {
        Self::new(BV::from_u64(x, WIDTH.get()))
    }
    fn and(self, b: Self) -> Self {
        Self::new(self.get().bvand(b.get()))
    }
    fn or(self, b: Self) -> Self {
        Self::new(self.get().bvor(b.get()))
    }
    fn xor(self, b: Self) -> Self {
        Self::new(self.get().bvxor(b.get()))
    }
    fn shl(self, b: Self) -> Self {
        Self::new(self.get().bvshl(b.get()))
    }
    fn shr(self, b: Self) -> Self {
        Self::new(self.get().bvlshr(b.get()))
    }
    fn sub(self, b: Self) -> Self {
        Self::new(self.get().bvsub(b.get()))
    }
    fn add(self, b: Self) -> Self {
        let (a, b) = (self.get(), b.get());
        Self::guard(a.bvadd_no_overflow(&b, false));
        Self::new(a.bvadd(b))
    }
    fn mul(self, b: Self) -> Self {
        let (a, b) = (self.get(), b.get());
        Self::guard(a.bvmul_no_overflow(&b, false));
        Self::new(a.bvmul(b))
    }
    fn sat_add(self, b: Self) -> Self {
        let (a, b) = (self.get(), b.get());
        let sum = a.bvadd(b);
        let max = BV::from_u64(u64::MAX, WIDTH.get());
        Self::new(sum.bvult(&a).ite(&max, &sum))
    }
    fn if_eq(self, b: Self, yes: Self, no: Self) -> Self {
        Self::new(self.get().eq(b.get()).ite(&yes.get(), &no.get()))
    }
    fn if_lt(self, b: Self, yes: Self, no: Self) -> Self {
        Self::new(self.get().bvult(b.get()).ite(&yes.get(), &no.get()))
    }
}
/// Evaluate a step or property at one width. Returns its words and overflow guards.
pub fn lift<const N: usize, const K: usize>(
    width: u32,
    inputs: &[BV; N],
    f: impl FnOnce([Sym; N]) -> [Sym; K],
) -> ([BV; K], Vec<Bool>) {
    TERMS.with_borrow_mut(Vec::clear);
    WIDTH.set(width);
    let out = f(inputs.clone().map(Sym::new)).map(Sym::get);
    (out, GUARDS.take())
}

// Zero- and one-element `and`/`or` are legal in Z3 but not in SMT-LIB.
fn all(xs: &[Bool]) -> Bool {
    match xs {
        [] => Bool::from_bool(true),
        [x] => x.clone(),
        _ => Bool::and(xs),
    }
}
fn any(xs: &[Bool]) -> Bool {
    match xs {
        [x] => x.clone(),
        _ => Bool::or(xs),
    }
}

#[derive(Clone, Copy, Debug)]
pub struct Encoding {
    /// Sufficient width from Proto::narrow instead of the native 32 or 64 bits.
    pub narrow: bool,
    /// Substitute next-state terms instead of declaring next-state variables.
    pub functional: bool,
    pub simplify: bool,
    /// Solver for QF_BV instead of Z3's default combined solver.
    pub qfbv: bool,
    /// push/pop per depth instead of one activation literal per depth.
    pub push: bool,
    /// One query for all depths instead of one per depth.
    pub oneshot: bool,
}
impl Encoding {
    /// Letters: n narrow, f functional, s simplify, q QF_BV, p push/pop, o oneshot.
    pub fn parse(s: &str) -> Self {
        assert!(s.chars().all(|c| "nfsqpo-".contains(c)), "bad encoding {s}");
        Self {
            narrow: s.contains('n'),
            functional: s.contains('f'),
            simplify: s.contains('s'),
            qfbv: s.contains('q'),
            push: s.contains('p'),
            oneshot: s.contains('o'),
        }
    }
    pub fn width<const N: usize, P: Proto<N>>(&self, p: &P) -> u32 {
        if self.narrow {
            p.narrow()
        } else {
            8 * size_of::<P::C>() as u32
        }
    }
}

pub struct Unroll<'a, P, const N: usize> {
    p: &'a P,
    e: Encoding,
    width: u32,
    pub phase: BV,
    pub data: [BV; N],
    frontier: Vec<u32>,
    pub actions: Vec<(BV, BV)>,
}
impl<'a, const N: usize, P: Proto<N>> Unroll<'a, P, N> {
    pub fn new(p: &'a P, e: Encoding) -> Self {
        let width = e.width(p);
        Self {
            p,
            e,
            width,
            phase: BV::from_u64(0, 8),
            data: p.init().map(|x| BV::from_u64(x, width)),
            frontier: vec![0],
            actions: vec![],
        }
    }
    fn tidy(&self, x: Bool) -> Bool {
        if self.e.simplify {
            x.simplify()
        } else {
            x
        }
    }
    fn at(&self, phase: u32) -> Bool {
        self.phase.eq(BV::from_u64(phase as u64, 8))
    }
    pub fn bad(&self) -> Bool {
        let per_phase: Vec<_> = self
            .frontier
            .iter()
            .map(|&ph| {
                let ([b], _) = lift(self.width, &self.data, |s| [self.p.bad(ph, s)]);
                self.at(ph) & b.eq(BV::from_u64(0, self.width)).not()
            })
            .collect();
        self.tidy(any(&per_phase))
    }
    /// Advance one action. Returns (transition constraint, no-overflow condition).
    pub fn extend(&mut self) -> (Bool, Bool) {
        let (d, w, n) = (self.actions.len(), self.width, self.p.choices());
        let op = BV::new_const(format!("op{d}"), 2);
        // A narrow payload needs no range constraint when n is a power of two.
        let bits = (u32::BITS - (n - 1).leading_zeros()).max(1);
        let raw = BV::new_const(format!("i{d}"), if self.e.narrow { bits } else { w });
        let last = BV::from_u64(n as u64 - 1, raw.get_size());
        let mut constraint = vec![raw.bvule(&last)];
        let i = raw.zero_ext(w - raw.get_size());

        let mut post: Vec<(u32, [BV; N])> = vec![]; // one symbolic result per op
        let mut guards = vec![];
        let mut edges = vec![];
        let mut frontier = vec![];
        for &pre in &self.frontier {
            for &(o, to) in self.p.edges(pre) {
                let taken = op.eq(BV::from_u64(o as u64, 2));
                if !post.iter().any(|x| x.0 == o) {
                    let input = i.clone();
                    let (next, g) = lift(w, &self.data, |s| self.p.step(o, Sym::new(input), s));
                    guards.extend(g.iter().map(|g| taken.implies(g)));
                    post.push((o, next));
                }
                edges.push((self.at(pre) & taken, o, to));
                if !frontier.contains(&to) {
                    frontier.push(to)
                }
            }
        }
        let guard = self.tidy(all(&guards));
        if self.e.functional {
            constraint.push(any(&edges.iter().map(|e| e.0.clone()).collect::<Vec<_>>()));
            let mut phase = BV::from_u64(edges[0].2 as u64, 8);
            for (cond, _, to) in &edges[1..] {
                phase = cond.ite(&BV::from_u64(*to as u64, 8), &phase);
            }
            let (_, mut data) = post.remove(0);
            for (o, next) in post {
                let cond = op.eq(BV::from_u64(o as u64, 2));
                for (x, y) in data.iter_mut().zip(next) {
                    *x = cond.ite(&y, x);
                }
            }
            if self.e.simplify {
                phase = phase.simplify();
                data = data.map(|x| x.simplify());
            }
            (self.phase, self.data) = (phase, data);
        } else {
            let mut j = 0;
            let data = [(); N].map(|_| {
                j += 1;
                BV::new_const(format!("s{}_{}", d + 1, j - 1), w)
            });
            let phase = BV::new_const(format!("phase{}", d + 1), 8);
            let cases: Vec<_> = edges
                .iter()
                .map(|(cond, o, to)| {
                    let next = &post.iter().find(|x| x.0 == *o).unwrap().1;
                    let mut c = vec![cond.clone(), phase.eq(BV::from_u64(*to as u64, 8))];
                    c.extend(data.iter().zip(next).map(|(x, y)| x.eq(y)));
                    all(&c)
                })
                .collect();
            constraint.push(any(&cases));
            (self.phase, self.data) = (phase, data);
        }
        self.frontier = frontier;
        self.actions.push((op, raw));
        (self.tidy(all(&constraint)), guard)
    }
}

/// Lets another thread interrupt only while a check is running. Interrupting
/// `simplify` or a model evaluation would yield a null term. The caller must make
/// `stopped` true before it interrupts.
#[derive(Default)]
pub struct Gate {
    solving: Mutex<bool>,
}
impl Gate {
    pub fn interrupt(&self, z3: &z3::ContextHandle) {
        if *self.solving.lock().unwrap() {
            z3.interrupt()
        }
    }
    #[cfg(test)]
    pub fn wait_until_solving(&self, done: &std::sync::atomic::AtomicBool) {
        while !*self.solving.lock().unwrap() && !done.load(std::sync::atomic::Ordering::Relaxed) {}
    }
}
#[derive(Default, Debug)]
pub struct Times {
    pub unroll: Duration,
    pub solve: Duration,
}

pub fn solver(e: Encoding, timeout_ms: u32) -> Solver {
    let s = if e.qfbv {
        Solver::new_for_logic("QF_BV").unwrap()
    } else {
        Solver::new()
    };
    let mut params = Params::new();
    params.set_u32("timeout", timeout_ms);
    params.set_u32("random_seed", 0);
    s.set_params(&params);
    s
}

/// Same queries as Region.check in engine/hybrid.py: at each depth ask for a bad
/// state (or an arithmetic overflow), then assert its refuted negation.
pub fn smt<const N: usize, P: Proto<N>>(
    p: &P,
    depth: usize,
    e: Encoding,
    timeout_ms: u32,
    gate: &Gate,
    stopped: &dyn Fn() -> bool,
) -> (Verdict, Times) {
    let mut times = Times::default();
    let s = solver(e, timeout_ms);
    let mut u = Unroll::new(p, e);
    let mut history = vec![]; // (bad, guard) per depth
    let mut stop = None;
    for d in 0..=depth {
        if stopped() {
            stop = Some("cancelled".into());
            break;
        }
        let start = Instant::now();
        let mut guard = Bool::from_bool(true);
        if d > 0 {
            let constraint;
            (constraint, guard) = u.extend();
            s.assert(&constraint);
        }
        let bad = u.bad();
        history.push((bad.clone(), guard.clone()));
        let activate = Bool::new_const(format!("check{d}"));
        let query = if e.oneshot {
            any(&history.iter().map(|(b, g)| b | g.not()).collect::<Vec<_>>())
        } else {
            &bad | guard.not()
        };
        if e.oneshot && d < depth {
            times.unroll += start.elapsed();
            continue;
        }
        if e.push {
            s.push();
            s.assert(&query);
        } else {
            s.assert(activate.implies(&query));
        }
        times.unroll += start.elapsed();

        let start = Instant::now();
        *gate.solving.lock().unwrap() = true;
        let result = if e.push {
            s.check()
        } else {
            s.check_assumptions(std::slice::from_ref(&activate))
        };
        *gate.solving.lock().unwrap() = false;
        times.solve += start.elapsed();
        match result {
            SatResult::Unknown => {
                stop = Some(s.get_reason_unknown().unwrap_or_default());
                break;
            }
            // An interrupt that lands as a check answers Sat leaves the context cancelled
            // and the model unreadable. The flag is always set before an interrupt.
            SatResult::Sat if stopped() => {
                stop = Some("cancelled".into());
                break;
            }
            SatResult::Sat => {
                let m = s.get_model().unwrap();
                let truth = |b: &Bool| m.eval(b, true).unwrap().as_bool().unwrap();
                let first = history.iter().position(|(b, g)| truth(b) || !truth(g));
                let first = first.expect("model satisfies no disjunct");
                if !truth(&history[first].1) {
                    stop = Some("arithmetic overflow reachable".into());
                    break;
                }
                let value = |x: &BV| m.eval(x, true).unwrap().as_u64().unwrap() as u32;
                let actions = u.actions[..first].iter();
                let actions = actions.map(|(o, i)| value(o) * p.choices() + value(i));
                return (witness(p, actions.collect()), times);
            }
            SatResult::Unsat => {
                if e.push {
                    s.pop(1);
                } else {
                    s.assert(activate.not());
                }
                s.assert(query.not());
            }
        }
    }
    let verdict = match stop {
        Some(reason) => Verdict::Unknown(reason),
        None => Verdict::Safe {
            depth: Some(depth),
            states: None,
        },
    };
    (verdict, times)
}

/// The one-shot query as SMT-LIB, for a second solver.
pub fn export<const N: usize, P: Proto<N>>(p: &P, depth: usize, e: Encoding) -> String {
    let s = solver(e, 0);
    let mut u = Unroll::new(p, e);
    let mut bad = vec![u.bad()];
    for _ in 0..depth {
        let (constraint, guard) = u.extend();
        s.assert(&constraint);
        bad.push(u.bad());
        bad.push(guard.not());
    }
    s.assert(any(&bad));
    // Z3's overflow predicate has no SMT-LIB counterpart under the same name.
    let (w, sort) = (u.width, format!("(_ BitVec {})", u.width));
    let wide = |x| format!("((_ zero_extend {w}) {x})");
    let product = format!("(bvmul {} {})", wide("a"), wide("b"));
    format!(
        "(set-logic QF_BV)\n(define-fun bvumul_noovfl ((a {sort}) (b {sort})) Bool\n  (= ((_ extract {} {w}) {product}) (_ bv0 {w})))\n{}",
        2 * w - 1,
        s.to_smt2()
    )
}
