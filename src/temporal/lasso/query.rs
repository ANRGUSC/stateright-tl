//! From formulas and predicates to numbered nodes and bit columns.
use super::{
    super::{ltl::Expr, *},
    LassoFailure,
    worker::{Ids, column_frame, keep_frame},
};

/// Lasso rewrites a formula as a tree, so subformulas shared in Rust are copied there. Bound the copies.
pub(super) const MAX_TREE: u64 = 1 << 14;
/// As in the Rust engine.
const MAX_DEPTH: usize = 256;

/// An operator of the protocol with up to two operands. The operand of an atom is a column.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(super) struct Node(pub u8, pub u32, pub u32);
pub(super) const FALSE: u8 = 0;
pub(super) const TRUE: u8 = 1;
pub(super) const ATOM: u8 = 2;
pub(super) const NOT: u8 = 3;
pub(super) const AND: u8 = 4;
pub(super) const OR: u8 = 5;
pub(super) const NEXT: u8 = 6;
pub(super) const UNTIL: u8 = 7;
pub(super) const RELEASE: u8 = 8;

/// The nodes of a formula, operands first, each shared subformula once. Atoms refer to `atoms`.
pub(super) struct Lowered<'f, S, A> {
    pub nodes: Vec<Node>,
    pub atoms: Vec<&'f Formula<S, A>>,
}
impl<'f, S, A> Lowered<'f, S, A> {
    pub fn new(p: &'f Formula<S, A>) -> Result<Self, LassoFailure> {
        let mut out = Self {
            nodes: vec![],
            atoms: vec![],
        };
        // Each node with the depth and size of its tree.
        let mut ids = HashMap::new();
        out.lower(p, 0, &mut ids)?;
        Ok(out)
    }
    fn lower(
        &mut self,
        f: &'f Formula<S, A>,
        above: usize,
        ids: &mut HashMap<usize, (u32, usize, u64)>,
    ) -> Result<(u32, usize, u64), LassoFailure> {
        use Expr::*;
        let deep = || LassoFailure::Unsupported(format!("formula depth exceeds {MAX_DEPTH}"));
        if above > MAX_DEPTH {
            return Err(deep());
        }
        let key = Arc::as_ptr(&f.0) as usize;
        if let Some(&known) = ids.get(&key) {
            // A shared subformula may hang deeper here than where it was first seen.
            return if above + known.1 > MAX_DEPTH {
                Err(deep())
            } else {
                Ok(known)
            };
        }
        let mut sub = |g| self.lower(g, above + 1, ids);
        let (op, a, b) = match f.0.as_ref() {
            Const(v) => (if *v { TRUE } else { FALSE }, None, None),
            Atom(..) => (ATOM, None, None),
            Not(a) => (NOT, Some(sub(a)?), None),
            Next(a) => (NEXT, Some(sub(a)?), None),
            And(a, b) => (AND, Some(sub(a)?), Some(sub(b)?)),
            Or(a, b) => (OR, Some(sub(a)?), Some(sub(b)?)),
            Until(a, b) => (UNTIL, Some(sub(a)?), Some(sub(b)?)),
            Release(a, b) => (RELEASE, Some(sub(a)?), Some(sub(b)?)),
        };
        let operands = || [a, b].into_iter().flatten();
        let depth = operands().map(|x| x.1 + 1).max().unwrap_or(0);
        let size = operands().fold(1u64, |n, x| n.saturating_add(x.2));
        if size > MAX_TREE {
            return Err(LassoFailure::Unsupported(format!(
                "the formula has more than {MAX_TREE} nodes once shared subformulas are written out"
            )));
        }
        let mut node = Node(op, a.map_or(0, |x| x.0), b.map_or(0, |x| x.0));
        if op == ATOM {
            node.1 = self.atoms.len() as u32;
            self.atoms.push(f);
        }
        let entry = (self.nodes.len() as u32, depth, size);
        self.nodes.push(node);
        ids.insert(key, entry);
        Ok(entry)
    }
}

/// The values of one predicate, a bit for each state, or for each step in row order.
pub(super) struct Column {
    pub steps: bool,
    pub bits: Vec<u8>,
}
#[derive(Default)]
struct Writer {
    bits: Vec<u8>,
    len: usize,
}
impl Writer {
    fn push(&mut self, bit: bool) {
        if self.len % 8 == 0 {
            self.bits.push(0);
        }
        *self.bits.last_mut().unwrap() |= (bit as u8) << (self.len % 8);
        self.len += 1;
    }
}
fn bit(bits: &[u8], i: usize) -> bool {
    bits[i / 8] >> (i % 8) & 1 == 1
}

/// How many columns the worker holds, and whether it must first drop some.
#[derive(Clone, Copy, Default)]
pub(super) struct Sent {
    pub columns: usize,
    pub epoch: u64,
}

/// Every predicate evaluated in a session. The position of a column is its number in the protocol. Fairness
/// class j has columns 2j, enabled, and 2j + 1, taken. Atoms follow.
pub(super) struct Columns<S, A> {
    pub all: Vec<Column>,
    /// By address. Holding the formula keeps its address from being reused for another predicate.
    atoms: HashMap<usize, (Formula<S, A>, usize)>,
    fairness: Option<usize>,
    /// Grows whenever atoms are dropped.
    epoch: u64,
}
impl<S, A> Default for Columns<S, A> {
    fn default() -> Self {
        Self {
            all: vec![],
            atoms: HashMap::new(),
            fairness: None,
            epoch: 0,
        }
    }
}
impl<S, A> Columns<S, A> {
    const MAX_COLUMNS: usize = 4096;
    const MAX_BYTES: usize = 256 << 20;

    /// Evaluate what is new and number the atoms of a formula.
    pub fn prepare<M: Model<State = S, Action = A>>(
        &mut self,
        g: &Graph<M>,
        fs: &[Fairness<S, A>],
        formula: &Lowered<S, A>,
        limits: &Limits,
    ) -> Result<Vec<Node>, Reason> {
        let keep = match self.fairness {
            Some(n) => n,
            None => {
                self.all = fairness(g, fs, limits)?;
                *self.fairness.insert(self.all.len())
            }
        };
        let bytes: usize = self.all[keep..].iter().map(|c| c.bits.len()).sum();
        if bytes > Self::MAX_BYTES || self.all.len() - keep > Self::MAX_COLUMNS {
            self.all.truncate(keep);
            self.atoms.clear();
            self.epoch += 1;
        }
        for &f in &formula.atoms {
            let key = Arc::as_ptr(&f.0) as usize;
            if !self.atoms.contains_key(&key) {
                let column = atom(g, f, limits)?;
                self.atoms.insert(key, (f.clone(), self.all.len()));
                self.all.push(column);
            }
        }
        self.numbered(formula)
            .ok_or_else(|| Reason::Internal("an atom has no column".into()))
    }
    /// The nodes of a formula whose atoms are all evaluated.
    pub fn numbered(&self, formula: &Lowered<S, A>) -> Option<Vec<Node>> {
        let number = |n: &Node| match n.0 {
            ATOM => {
                let key = Arc::as_ptr(&formula.atoms[n.1 as usize].0) as usize;
                Some(Node(ATOM, self.atoms.get(&key)?.1 as u32, 0))
            }
            _ => Some(*n),
        };
        formula.nodes.iter().map(number).collect()
    }
    /// Frames that bring the worker up to date.
    pub fn unsent(&self, ids: Ids, sent: &mut Sent) -> Vec<Vec<u8>> {
        let mut frames = vec![];
        if sent.epoch != self.epoch {
            let keep = sent.columns.min(self.fairness.unwrap_or(0));
            frames.push(keep_frame(ids, keep as u32));
            sent.columns = keep;
            sent.epoch = self.epoch;
        }
        for (i, c) in self.all.iter().enumerate().skip(sent.columns) {
            frames.push(column_frame(ids, i as u32, c));
        }
        sent.columns = self.all.len();
        frames
    }
    /// Evaluate the fairness classes and the atoms of a query again along a trace. Name one that no longer gives
    /// the exported value.
    pub fn impure<M: Model<State = S, Action = A>>(
        &self,
        g: &Graph<M>,
        fs: &[Fairness<S, A>],
        nodes: &[Node],
        t: &Trace,
        limits: &Limits,
    ) -> Result<Option<String>, Reason> {
        if !g.connected(t) {
            return Ok(None);
        }
        let mut first = vec![0];
        for row in &g.out {
            first.push(first.last().unwrap() + row.len());
        }
        let used: std::collections::HashSet<_> = nodes
            .iter()
            .filter(|n| n.0 == ATOM)
            .map(|n| n.1 as usize)
            .collect();
        let atoms: Vec<_> = self
            .atoms
            .values()
            .filter(|a| used.contains(&a.1))
            .collect();
        for &(s, k) in t.prefix.iter().chain(&t.cycle) {
            limits.poll()?;
            let e = &g.out[s][k];
            let (from, to) = (&g.states[s], &g.states[e.to]);
            for (f, i) in &atoms {
                let Expr::Atom(name, test, _) = f.0.as_ref() else {
                    continue;
                };
                let c = &self.all[*i];
                let at = if c.steps { first[s] + k } else { s };
                if test(from, e.action.as_ref(), to) != bit(&c.bits, at) {
                    return Ok(Some(name.clone()));
                }
            }
            for (j, f) in fs.iter().enumerate() {
                let taken = e.action.as_ref().is_some_and(|a| (f.taken)(from, a, to));
                let enabled = f.enabled.as_ref().map(|p| p(from));
                if taken != bit(&self.all[2 * j + 1].bits, first[s] + k)
                    || enabled.is_some_and(|v| v != bit(&self.all[2 * j].bits, s))
                {
                    return Ok(Some(f.name.clone()));
                }
            }
        }
        Ok(None)
    }
}

/// A step is taken only by an action, never by a stutter. A class is enabled where one of the outgoing steps
/// would take it, unless a predicate says otherwise. This is what `Graph::fair` checks.
fn fairness<M: Model>(
    g: &Graph<M>,
    fs: &[Fairness<M::State, M::Action>],
    limits: &Limits,
) -> Result<Vec<Column>, Reason> {
    let mut columns = vec![];
    for f in fs {
        let (mut enabled, mut taken) = (Writer::default(), Writer::default());
        for (s, row) in g.states.iter().zip(&g.out) {
            limits.poll()?;
            let mut any = false;
            for e in row {
                let hit = e
                    .action
                    .as_ref()
                    .is_some_and(|a| (f.taken)(s, a, &g.states[e.to]));
                any |= hit;
                taken.push(hit);
            }
            enabled.push(f.enabled.as_ref().map_or(any, |p| p(s)));
        }
        for (steps, w) in [(false, enabled), (true, taken)] {
            columns.push(Column {
                steps,
                bits: w.bits,
            });
        }
    }
    Ok(columns)
}
fn atom<M: Model>(
    g: &Graph<M>,
    f: &Formula<M::State, M::Action>,
    limits: &Limits,
) -> Result<Column, Reason> {
    let Expr::Atom(_, test, local) = f.0.as_ref() else {
        return Err(Reason::Internal("not an atom".into()));
    };
    let mut w = Writer::default();
    for (s, row) in g.states.iter().zip(&g.out) {
        limits.poll()?;
        if *local {
            w.push(test(s, None, s));
        } else {
            for e in row {
                w.push(test(s, e.action.as_ref(), &g.states[e.to]));
            }
        }
    }
    Ok(Column {
        steps: !*local,
        bits: w.bits,
    })
}
