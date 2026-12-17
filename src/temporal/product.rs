//! Generalized Büchi tableau with transition acceptance, generated only on reachable edges.
use super::{ltl::Expr, *};
use tlx_live::{Bits, Fairness as Class, Graph as Live};

#[derive(Clone, Copy)]
enum Node<'a, S, A> {
    C(bool),
    Lit(&'a dyn Fn(&S, Option<&A>, &S) -> bool, bool),
    Both(usize, usize),
    Either(usize, usize),
    X(usize),
    U(usize, usize),
    R(usize, usize),
}
pub(super) struct Arena<'a, S, A> {
    nodes: Vec<Node<'a, S, A>>,
    ids: HashMap<(usize, bool), usize>,
    pub(super) untils: Vec<usize>,
}
impl<'a, S, A> Arena<'a, S, A> {
    pub(super) fn negated(p: &'a Formula<S, A>) -> Result<(Self, usize), Reason> {
        let mut a = Self {
            nodes: vec![],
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
        let key = (Arc::as_ptr(&f.0) as usize, neg);
        if let Some(&i) = self.ids.get(&key) {
            return Ok(i);
        }
        use Expr::*;
        let n = match f.0.as_ref() {
            Const(v) => Node::C(*v ^ neg),
            Atom(_, p) => Node::Lit(&**p, neg),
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
        self.ids.insert(key, id);
        Ok(id)
    }
}
#[derive(Clone, Default)]
struct Branch {
    todo: Vec<usize>,
    seen: Vec<bool>,
    next: Vec<usize>,
    defer: Vec<bool>,
}
impl<'a, S, A> Arena<'a, S, A> {
    /// For one letter, enumerate consistent successor obligations and postponed untils.
    pub(super) fn expand(
        &self,
        obligations: &[usize],
        letter: (&S, Option<&A>, &S),
        limits: &Limits,
        mut emit: impl FnMut(Vec<usize>, &[bool]) -> Result<(), Reason>,
    ) -> Result<(), Reason> {
        let mut work = vec![Branch {
            todo: obligations.to_vec(),
            seen: vec![false; self.nodes.len()],
            next: vec![],
            defer: vec![false; self.nodes.len()],
        }];
        'branch: while let Some(mut b) = work.pop() {
            limits.poll()?;
            while let Some(i) = b.todo.pop() {
                if b.seen[i] {
                    continue;
                }
                b.seen[i] = true;
                use Node::*;
                match self.nodes[i] {
                    C(false) => continue 'branch,
                    C(true) => (),
                    Lit(test, neg) => {
                        if test(letter.0, letter.1, letter.2) == neg {
                            continue 'branch;
                        }
                    }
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
            emit(b.next, &b.defer)?;
        }
        Ok(())
    }
}
type Key = (usize, Vec<usize>);
pub(super) fn insert(
    keys: &mut Vec<Key>,
    ids: &mut HashMap<Key, u32>,
    key: Key,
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
impl<M: Model> Graph<'_, M> {
    /// Universal LTL over all fair infinite runs. No fair behavior is explicitly inconclusive.
    pub fn check(
        &self,
        p: &Formula<M::State, M::Action>,
        fs: &[Fairness<M::State, M::Action>],
    ) -> Verdict {
        self.product(p, fs, None, 1)
            .unwrap_or_else(Verdict::Inconclusive)
    }
    /// Split reachable cyclic components among workers for fairness feasibility
    /// and negated product acceptance. The serial backend remains the default.
    pub fn check_parallel(
        &self,
        p: &Formula<M::State, M::Action>,
        fs: &[Fairness<M::State, M::Action>],
        workers: usize,
    ) -> Verdict {
        self.product(p, fs, None, workers)
            .unwrap_or_else(Verdict::Inconclusive)
    }
    /// Check and export the reachable negated product, including acceptance
    /// classes and projection. Opt-in because this retains a second copy.
    pub fn product_evidence(
        &self,
        p: &Formula<M::State, M::Action>,
        fs: &[Fairness<M::State, M::Action>],
    ) -> Result<(Verdict, serde_json::Value), Reason> {
        let mut snapshot = serde_json::Value::Null;
        let verdict = self.product(p, fs, Some(&mut snapshot), 1)?;
        Ok((verdict, snapshot))
    }
    fn product(
        &self,
        p: &Formula<M::State, M::Action>,
        fs: &[Fairness<M::State, M::Action>],
        snapshot: Option<&mut serde_json::Value>,
        workers: usize,
    ) -> Result<Verdict, Reason> {
        if workers == 0 {
            return Err(Reason::Invalid("zero workers".into()));
        }
        let (a, root) = Arena::negated(p)?;
        let (base, mut classes) = self.valuations(fs)?;
        if !fs.is_empty() && fair::acceptance(&self.limits, &base, &classes, workers)?.is_none() {
            return Err(Reason::NoFairBehavior);
        }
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
        let mut ids = HashMap::new();
        let mut keys = vec![];
        let mut projection = vec![];
        for &s in &self.roots {
            live.init
                .push(insert(&mut keys, &mut ids, (s, vec![root]), &self.limits)?)
        }
        let mut i = 0;
        let mut count = 0usize;
        while i < keys.len() {
            self.limits.poll()?;
            let (s, obligations) = keys[i].clone();
            let mut enabled = base.state_bits[s].clone();
            for j in offset..classes.len() {
                enabled.set(j as u32, true)
            }
            live.state_bits.push(enabled);
            let mut edges = vec![];
            let mut slots = vec![];
            for (k, e) in self.out[s].iter().enumerate() {
                a.expand(
                    &obligations,
                    (&self.states[s], e.action.as_ref(), &self.states[e.to]),
                    &self.limits,
                    |next, defer| {
                        if self.limits.product_edges.is_some_and(|n| count >= n)
                            || edges.len() >= u32::MAX as usize - 1
                        {
                            return Err(Reason::Product);
                        }
                        let target = insert(&mut keys, &mut ids, (e.to, next), &self.limits)?;
                        let mut bits: Bits = base.edges[s][k].1.clone();
                        for (j, &u) in a.untils.iter().enumerate() {
                            bits.set((offset + j) as u32, !defer[u])
                        }
                        edges.push((target, bits));
                        slots.push((s, k));
                        count += 1;
                        Ok(())
                    },
                )?
            }
            live.edges.push(edges);
            projection.push(slots);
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
                        json!({"to":dst,"slot":projection[i][k].1,"taken":taken})
                    })
                    .collect();
                rows.push(json!({"state":keys[i].0,"obligations":keys[i].1,"enabled":enabled,"edges":edges}));
            }
            let strong: Vec<_> = classes.iter().map(|c| c.strong).collect();
            *snapshot = json!({"schema":"stateright.product/1","initial":live.init,"strong":strong,
                "user_classes":offset,"until":a.untils,"rows":rows});
        }
        drop(keys);
        drop(base);
        let Some(l) = fair::acceptance(&self.limits, &live, &classes, workers)? else {
            return Ok(Verdict::Verified);
        };
        let map = |part: Vec<(u32, u32)>| {
            part.into_iter()
                .map(|(i, k)| projection[i as usize][k as usize])
                .collect::<Vec<Hop>>()
        };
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
        Ok(Verdict::Violated(t))
    }
}
