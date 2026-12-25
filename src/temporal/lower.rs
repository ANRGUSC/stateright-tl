//! Thin adapter from graphs, formulas and closures to the verified kernel.
//!
//! The kernel in `kernel.rs` is proved correct for its input tables. This file
//! is not. It evaluates every closure once per state or edge, copies the graph
//! to compressed rows and flattens the formula. A closure must therefore be a
//! pure function of its arguments. See docs/temporal/verified.md.
use super::{ltl::Expr, *};

type Test<S> = dyn Fn(&S) -> bool;

/// Passes cancellation and deadlines to the kernel and remembers the reason.
struct Watch<'a> {
    limits: &'a Limits,
    reason: Option<Reason>,
    calls: u32,
}
impl kernel::Poll for Watch<'_> {
    fn poll(&mut self) -> bool {
        // Reading the clock on every step would dominate small products.
        self.calls = self.calls.wrapping_add(1);
        if self.calls % 64 == 1 && self.reason.is_none() {
            self.reason = self.limits.poll().err();
        }
        self.reason.is_none()
    }
}

/// For questions that are about the graph itself, not a product with a formula.
pub(super) const UNLIMITED: kernel::Limits = kernel::Limits {
    nodes: usize::MAX,
    edges: usize::MAX,
};

/// A graph and its fairness classes as tables.
pub(super) struct Tables {
    graph: kernel::Graph,
    pub(super) fair: Vec<kernel::Class>,
}

pub(super) fn formula(nodes: Vec<kernel::Node>, atoms: Vec<Vec<bool>>) -> kernel::Formula {
    kernel::Formula {
        root: nodes.len() - 1,
        nodes,
        atoms,
    }
}

struct Flat<'f, S, A> {
    nodes: Vec<kernel::Node>,
    /// Each atom, and whether it reads only the source state.
    tests: Vec<(&'f ltl::Test<S, A>, bool)>,
    ids: HashMap<usize, usize>,
}
impl<'f, S, A> Flat<'f, S, A> {
    /// Operands before operators. Shared subformulas are emitted once.
    fn add(&mut self, f: &'f Formula<S, A>, depth: usize) -> Result<usize, Reason> {
        if depth > 256 {
            return Err(Reason::Unsupported("formula depth exceeds 256".into()));
        }
        let key = Arc::as_ptr(&f.0) as usize;
        if let Some(&i) = self.ids.get(&key) {
            return Ok(i);
        }
        let mut sub = |x| self.add(x, depth + 1);
        let node = match f.0.as_ref() {
            Expr::Const(v) => kernel::Node::Const(*v),
            Expr::Atom(_, test, local) => {
                self.tests.push((&**test, *local));
                kernel::Node::Atom(self.tests.len() - 1)
            }
            Expr::Not(a) => kernel::Node::Not(sub(a)?),
            Expr::And(a, b) => kernel::Node::And(sub(a)?, sub(b)?),
            Expr::Or(a, b) => kernel::Node::Or(sub(a)?, sub(b)?),
            Expr::Next(a) => kernel::Node::Next(sub(a)?),
            Expr::Until(a, b) => kernel::Node::Until(sub(a)?, sub(b)?),
            Expr::Release(a, b) => kernel::Node::Release(sub(a)?, sub(b)?),
        };
        self.nodes.push(node);
        self.ids.insert(key, self.nodes.len() - 1);
        Ok(self.nodes.len() - 1)
    }
}

impl<M: Model> Graph<'_, M> {
    /// One truth value per edge, in row order.
    pub(super) fn edge_table(
        &self,
        test: impl Fn(&M::State, Option<&M::Action>, &M::State) -> bool,
    ) -> Result<Vec<bool>, Reason> {
        let mut table = Vec::with_capacity(self.stats.edges);
        for (s, row) in self.states.iter().zip(&self.out) {
            self.limits.poll()?;
            for e in row {
                table.push(test(s, e.action.as_ref(), &self.states[e.to]));
            }
        }
        Ok(table)
    }
    /// One truth value per state, copied to each of its edges.
    pub(super) fn state_table(
        &self,
        test: impl Fn(&M::State) -> bool,
    ) -> Result<Vec<bool>, Reason> {
        let mut table = Vec::with_capacity(self.stats.edges);
        for (s, row) in self.states.iter().zip(&self.out) {
            self.limits.poll()?;
            table.resize(table.len() + row.len(), test(s));
        }
        Ok(table)
    }
    /// A class enabled where it can be taken, unless `enabled` says otherwise.
    pub(super) fn class(
        &self,
        strong: bool,
        taken: impl Fn(&M::State, &M::Action, &M::State) -> bool,
        enabled: Option<&Test<M::State>>,
    ) -> Result<kernel::Class, Reason> {
        let taken = self.edge_table(|s, a, t| a.is_some_and(|a| taken(s, a, t)))?;
        let mut at = 0;
        let enabled = self
            .states
            .iter()
            .zip(&self.out)
            .map(|(s, row)| {
                let own = &taken[at..at + row.len()];
                at += row.len();
                enabled.map_or_else(|| own.contains(&true), |p| p(s))
            })
            .collect();
        Ok(kernel::Class {
            strong,
            enabled,
            taken,
        })
    }
    pub(super) fn tables(&self, fair: Vec<kernel::Class>) -> Tables {
        let mut row = Vec::with_capacity(self.out.len() + 1);
        let mut dst = Vec::with_capacity(self.stats.edges);
        row.push(0);
        for edges in &self.out {
            dst.extend(edges.iter().map(|e| e.to));
            row.push(dst.len());
        }
        Tables {
            graph: kernel::Graph {
                roots: self.roots.clone(),
                row,
                dst,
            },
            fair,
        }
    }
    /// The same classes in the form that the parallel search takes.
    pub(super) fn valuation(&self, t: &Tables) -> (tlx_live::Graph, Vec<tlx_live::Fairness>) {
        use tlx_live::Bits;
        let mut live = tlx_live::Graph {
            init: self.roots.iter().map(|&i| i as u32).collect(),
            ..Default::default()
        };
        let bits = |value: &dyn Fn(&kernel::Class) -> bool| {
            let mut bits = Bits::default();
            for (j, c) in t.fair.iter().enumerate() {
                if value(c) {
                    bits.set(j as u32, true)
                }
            }
            bits
        };
        let mut at = 0;
        for (s, row) in self.out.iter().enumerate() {
            live.state_bits.push(bits(&|c| c.enabled[s]));
            let edges = row.iter().enumerate();
            live.edges.push(
                edges
                    .map(|(k, e)| (e.to as u32, bits(&|c| c.taken[at + k])))
                    .collect(),
            );
            at += row.len();
        }
        let classes = t.fair.iter().enumerate();
        let classes = classes
            .map(|(j, c)| tlx_live::Fairness {
                strong: c.strong,
                enabled: j as u32,
                taken: j as u32,
            })
            .collect();
        (live, classes)
    }
    pub(super) fn fair_tables(
        &self,
        fs: &[Fairness<M::State, M::Action>],
    ) -> Result<Tables, Reason> {
        let fair: Result<_, _> = fs
            .iter()
            .map(|f| self.class(f.strong, &f.taken, f.enabled.as_deref()))
            .collect();
        Ok(self.tables(fair?))
    }
    pub(super) fn flatten(
        &self,
        p: &Formula<M::State, M::Action>,
    ) -> Result<kernel::Formula, Reason> {
        let mut flat = Flat {
            nodes: vec![],
            tests: vec![],
            ids: HashMap::new(),
        };
        // The root is the last node.
        flat.add(p, 0)?;
        let atoms: Result<_, _> = flat
            .tests
            .iter()
            .map(|&(test, local)| {
                if local {
                    self.state_table(|s| test(s, None, s))
                } else {
                    self.edge_table(test)
                }
            })
            .collect();
        Ok(formula(flat.nodes, atoms?))
    }
    pub(super) fn product_limits(&self) -> kernel::Limits {
        kernel::Limits {
            nodes: self.limits.product_nodes.unwrap_or(usize::MAX),
            edges: self.limits.product_edges.unwrap_or(usize::MAX),
        }
    }
    fn ask(&self, run: impl FnOnce(&mut Watch) -> kernel::Outcome) -> Result<Verdict, Reason> {
        #[cfg(test)]
        fair::SEARCHES.set(fair::SEARCHES.get() + 1);
        self.limits.poll()?;
        let mut watch = Watch {
            limits: &self.limits,
            reason: None,
            calls: 0,
        };
        match run(&mut watch) {
            kernel::Outcome::Verified => Ok(Verdict::Verified),
            kernel::Outcome::Violated(t) => Ok(Verdict::Violated(Trace {
                start: t.start,
                prefix: t.prefix,
                cycle: t.cycle,
            })),
            kernel::Outcome::Infeasible => Err(Reason::NoFairBehavior),
            kernel::Outcome::Invalid => Err(Reason::Internal("invalid kernel input".into())),
            kernel::Outcome::Stopped => Err(watch.reason.unwrap_or(Reason::Product)),
            kernel::Outcome::Internal => {
                Err(Reason::Internal("counterexample failed replay".into()))
            }
        }
    }
    /// Does every fair run satisfy the formula, and is there one?
    pub(super) fn verify(&self, t: &Tables, f: &kernel::Formula) -> Result<Verdict, Reason> {
        self.ask(|w| kernel::check(&t.graph, &t.fair, f, &self.product_limits(), w))
    }
    /// Is any run fair? Without assumptions every graph has one.
    pub(super) fn feasible(&self, t: &Tables) -> Result<(), Reason> {
        if t.fair.is_empty() {
            return Ok(());
        }
        self.ask(|w| kernel::feasible(&t.graph, &t.fair, &UNLIMITED, w))
            .map(|_| ())
    }
    /// Does every fair run satisfy the formula? Silent if there is none.
    pub(super) fn refute(
        &self,
        t: &Tables,
        f: &kernel::Formula,
        limits: &kernel::Limits,
    ) -> Result<Verdict, Reason> {
        self.ask(|w| kernel::refute(&t.graph, &t.fair, f, limits, w))
    }
    /// Replay a counterexample on the original closures. The kernel has replayed
    /// it on the tables, so a failure here points at this file or at a closure
    /// that is not pure.
    pub(super) fn confirm(
        &self,
        v: Verdict,
        p: &Formula<M::State, M::Action>,
        fs: &[Fairness<M::State, M::Action>],
    ) -> Result<Verdict, Reason> {
        if let Verdict::Violated(t) = &v
            && (!self.fair(t, fs) || self.holds(t, p) != Some(false))
        {
            return Err(Reason::Internal(
                "counterexample failed semantic check".into(),
            ));
        }
        Ok(v)
    }
}

/// Evidence for the successive existential queries in a fixed formula DAG.
pub(super) enum Evidence {
    Ignore,
    Collect(Vec<Vec<Trace>>),
    Replay(std::vec::IntoIter<Vec<Trace>>),
}

struct Batch<'a> {
    limits: &'a Limits,
    product: kernel::Limits,
    tables: &'a mut Tables,
    negated: kernel::Formula,
    replay: Option<std::vec::IntoIter<Trace>>,
    collect: bool,
    found: Vec<Trace>,
    labels: Vec<bool>,
    reason: Option<Reason>,
}

impl star_step::Batch for Batch<'_> {
    fn empty(&self) -> bool {
        self.tables.graph.roots.is_empty()
    }

    fn query(&mut self) -> star_step::Reply {
        use star_step::{Reply, Request};
        if let Err(reason) = self.limits.poll() {
            self.reason = Some(reason);
            return Reply::Stopped;
        }
        let request = match &mut self.replay {
            None => Request::Search,
            Some(row) => match row.next() {
                Some(t) => Request::Replay(kernel::Trace {
                    start: t.start,
                    prefix: t.prefix,
                    cycle: t.cycle,
                }),
                None => Request::Residual,
            },
        };
        let mut watch = Watch {
            limits: self.limits,
            reason: None,
            calls: 0,
        };
        let reply = star_step::step(
            &self.tables.graph,
            &self.tables.fair,
            &self.negated,
            &self.product,
            &mut watch,
            request,
        );
        self.reason = watch.reason;
        reply
    }

    fn record(&mut self, t: kernel::Trace) -> bool {
        let start = t.start;
        let roots = &mut self.tables.graph.roots;
        let Some(index) = roots.iter().position(|&s| s == start) else {
            return false;
        };
        self.labels[start] = true;
        roots.swap_remove(index);
        if self.collect {
            self.found.push(Trace {
                start,
                prefix: t.prefix,
                cycle: t.cycle,
            });
        }
        true
    }
}

impl<M: Model> Graph<'_, M> {
    /// Refute !path. A lasso proves one positive root. A Verified reply
    /// excludes all remaining roots at once, even when no fair run exists.
    pub(super) fn kernel_exists(
        &self,
        tables: &mut Tables,
        path: &Formula<usize, ()>,
        evidence: &mut Evidence,
    ) -> Result<Vec<bool>, Reason> {
        let mut flat = Flat {
            nodes: vec![],
            tests: vec![],
            ids: HashMap::new(),
        };
        let root = flat.add(path, 0)?;
        flat.nodes.push(kernel::Node::Not(root));
        let mut atoms = Vec::new();
        for (test, local) in flat.tests {
            if !local {
                return Err(Reason::Internal("non-state CTL* atom".into()));
            }
            let mut bits = Vec::with_capacity(self.stats.edges);
            for (i, row) in self.out.iter().enumerate() {
                self.limits.poll()?;
                bits.resize(bits.len() + row.len(), test(&i, None, &i));
            }
            atoms.push(bits);
        }
        // Replay consumes the same well-formed, bounded tables as refute.
        // The builder fixes the row lengths and all child indices.
        if tables.graph.row.len() > 4_000_000_000
            || tables.graph.dst.len() > 4_000_000_000
            || tables.fair.len() > 1_000_000_000
            || flat.nodes.len() > 1_000_000_000
        {
            return Err(Reason::Unsupported("CTL* kernel table limit".into()));
        }
        let negated = formula(flat.nodes, atoms);
        let labels = vec![false; self.states.len()];
        let replay = match evidence {
            Evidence::Replay(rows) => Some(
                rows.next()
                    .ok_or_else(|| Reason::Invalid("missing CTL* row".into()))?
                    .into_iter(),
            ),
            _ => None,
        };
        tables.graph.roots = (0..labels.len()).collect();
        use star_step::Reply;
        let mut batch = Batch {
            limits: &self.limits,
            product: self.product_limits(),
            tables,
            negated,
            replay,
            collect: matches!(evidence, Evidence::Collect(_)),
            found: Vec::new(),
            labels,
            reason: None,
        };
        match star_step::run(&mut batch) {
            Reply::Finish => {}
            Reply::BadWitness => return Err(Reason::Invalid("bad CTL* witness".into())),
            Reply::MissingWitness => return Err(Reason::Invalid("missing CTL* witness".into())),
            Reply::Stopped => return Err(batch.reason.unwrap_or(Reason::Product)),
            Reply::Internal | Reply::Found(_) => {
                return Err(Reason::Internal("CTL* kernel error".into()));
            }
        }
        if batch.replay.is_some_and(|mut row| row.next().is_some()) {
            return Err(Reason::Invalid("extra CTL* witness".into()));
        }
        if let Evidence::Collect(rows) = evidence {
            rows.push(batch.found);
        }
        self.limits.poll()?;
        Ok(batch.labels)
    }
}
