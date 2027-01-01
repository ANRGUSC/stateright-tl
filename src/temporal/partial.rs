//! Bugs from a model that is explored in part. See docs/temporal/partial.md.
use super::*;

#[cfg(doctest)]
#[doc = include_str!("../../docs/temporal/partial.md")]
struct Guide;

/// The part of a model's graph that fits the limits and the boundary.
///
/// It can show that something is wrong and never that all is well. Its checks
/// give `Violated`, `Witness` or `Inconclusive`, never `Verified` or
/// `Unreachable`. For these use [`Graph`], also through [`Partial::complete`].
///
/// ```
/// # use stateright::{Model, temporal::*};
/// # struct Counter;
/// # impl Model for Counter {
/// #     type State = u64; type Action = ();
/// #     fn init_states(&self) -> Vec<u64> { vec![0] }
/// #     fn actions(&self, _: &u64, out: &mut Vec<()>) { out.push(()) }
/// #     fn next_state(&self, s: &u64, _: ()) -> Option<u64> { Some(s + 1) }
/// # }
/// // This model has infinitely many states.
/// let limits = || Limits { states: Some(1000), ..Limits::default() };
/// assert!(Graph::explore(&Counter, Mode::Terminal, limits()).is_err());
/// let part = Partial::explore(&Counter, Mode::Terminal, limits()).unwrap();
/// assert!(matches!(part.invariant(|s| *s < 500), Verdict::Violated(_)));
/// assert_eq!(part.invariant(|s| *s < 5000), Verdict::Inconclusive(Reason::States));
/// ```
pub struct Partial<'a, M: Model> {
    /// Rows of open states can lack steps. Everything in it is reachable.
    graph: Graph<'a, M>,
    /// Some step of the state may be missing.
    open: Vec<bool>,
    /// What was met first of all that cut something off.
    missing: Option<Reason>,
}

impl<'a, M: Model> Partial<'a, M>
where
    M::State: Clone + Hash + Eq,
    M::Action: Clone,
{
    /// Explore breadth first, as [`Graph::explore`] does, but keep what there is
    /// when a limit or the boundary cuts something off.
    ///
    /// Steps out of the boundary, or to new states beyond the limits on states
    /// and depth, are left out and exploration goes on. The limits on edges and
    /// bytes, a deadline and a cancellation end it. An error means that not
    /// even an initial state is there.
    pub fn explore(model: &'a M, mode: Mode, limits: Limits) -> Result<Self, Reason> {
        let mut p = Self {
            graph: Graph {
                model,
                mode,
                limits,
                states: vec![],
                roots: vec![],
                out: Outgoing::default(),
                parent: vec![],
                stats: Stats::default(),
            },
            open: vec![],
            missing: None,
        };
        if let Err(r) = p.fill() {
            p.missing.get_or_insert(r);
        }
        #[cfg(feature = "csr-forward")]
        p.graph.out.pad(p.graph.states.len());
        p.open.resize(p.graph.states.len(), true);
        if p.graph.roots.is_empty() {
            let none = || Reason::Invalid("empty initial set".into());
            return Err(p.missing.unwrap_or_else(none));
        }
        Ok(p)
    }
    /// States up to `open.len()` are done. An error ends the exploration.
    fn fill(&mut self) -> Result<(), Reason> {
        let mut ids = HashMap::with_hasher(ahash::RandomState::new());
        let g = &mut self.graph;
        g.limits.poll()?;
        for s in g.model.init_states() {
            match g.intern(&mut ids, s, None, 0) {
                Ok(i) if g.roots.len() <= i => g.roots.push(i),
                Ok(_) => (),
                Err(r) => skip(&mut self.missing, r)?,
            }
        }
        let mut depth = 0;
        let mut end = g.states.len();
        while self.open.len() < g.states.len() {
            let i = self.open.len();
            if i == end {
                depth += 1;
                end = g.states.len();
            }
            g.limits.poll()?;
            let row = Graph::<M>::row(g.model, &g.states[i], &g.limits)?;
            #[cfg(feature = "csr-forward")]
            g.out.begin(i);
            let mut open = false;
            for (k, a, t) in row {
                let slot = g.out[i].len();
                // First, so that no state is left without the step to it.
                if g.limits.edges.is_some_and(|n| g.stats.edges >= n) {
                    return Err(Reason::Edges);
                }
                g.charge(std::mem::size_of::<Edge<M::Action>>())?;
                match g.intern(&mut ids, t, Some((i, slot)), depth + 1) {
                    Ok(to) => {
                        g.append_edge(i, Edge {
                            to,
                            index: Some(k),
                            action: Some(a),
                        });
                        g.stats.edges += 1;
                    }
                    Err(r) => {
                        g.stats.logical_bytes -= std::mem::size_of::<Edge<M::Action>>();
                        open = true;
                        skip(&mut self.missing, r)?;
                    }
                }
            }
            if !open && (g.mode == Mode::Tlc || g.out[i].is_empty()) {
                g.edge(
                    i,
                    Edge {
                        to: i,
                        index: None,
                        action: None,
                    },
                )?;
            }
            self.open.push(open);
        }
        g.limits.poll()
    }
}
/// Some class is enabled where one of its steps leaves, which takes all steps to know.
fn derived<S, A>(fs: &[Fairness<S, A>]) -> bool {
    fs.iter().any(|f| f.enabled.is_none())
}
/// Go on without what could not be added, or stop.
fn skip(missing: &mut Option<Reason>, r: Reason) -> Result<(), Reason> {
    match r {
        Reason::Boundary | Reason::States | Reason::Depth => {
            missing.get_or_insert(r);
            Ok(())
        }
        r => Err(r),
    }
}

impl<'a, M: Model> Partial<'a, M> {
    /// The whole graph, if nothing was cut off. Only this can be verified.
    pub fn complete(self) -> Result<Graph<'a, M>, Box<Self>> {
        match self.missing {
            None => Ok(self.graph),
            Some(_) => Err(Box::new(self)),
        }
    }
    /// The first thing that cut something off, or `None` if nothing did.
    pub fn missing(&self) -> Option<&Reason> {
        self.missing.as_ref()
    }
    pub fn states(&self) -> &[M::State] {
        self.graph.states()
    }
    pub fn initial(&self) -> &[usize] {
        self.graph.initial()
    }
    /// The steps found. If the state is [open](Self::open) there may be more.
    pub fn edges(&self, id: usize) -> &[Edge<M::Action>] {
        self.graph.edges(id)
    }
    /// Some step of this state may be missing.
    pub fn open(&self, id: usize) -> bool {
        self.open[id]
    }
    pub fn stats(&self) -> Stats {
        self.graph.stats()
    }
    /// Replace the limits, which also apply to checks. Needed after a deadline
    /// or a cancellation ended the exploration, since each would end the checks.
    pub fn with_limits(mut self, limits: Limits) -> Self {
        self.graph.limits = limits;
        self
    }
    /// Why the absence of a finding says nothing.
    fn unknown(&self) -> Verdict {
        let whole = || Reason::Unsupported("the graph is complete, see Partial::complete".into());
        Verdict::Inconclusive(self.missing.clone().unwrap_or_else(whole))
    }
    /// Let through only what a partial graph can show.
    fn only(&self, v: Verdict) -> Verdict {
        match v {
            Verdict::Verified | Verdict::Unreachable => self.unknown(),
            found => found,
        }
    }
    /// See [`Graph::invariant`].
    pub fn invariant(&self, p: impl Fn(&M::State) -> bool) -> Verdict {
        self.only(self.graph.invariant(p))
    }
    /// See [`Graph::reach`].
    pub fn reach(&self, p: impl Fn(&M::State) -> bool) -> Verdict {
        self.only(self.graph.reach(p))
    }
    /// See [`Graph::step_invariant`].
    pub fn step_invariant(&self, p: impl Fn(&M::State, &M::Action, &M::State) -> bool) -> Verdict {
        self.only(self.graph.step_invariant(p))
    }
    /// See [`Graph::deadlocks`]. Only states whose steps are all known count.
    pub fn deadlocks(&self, allowed: impl Fn(&M::State) -> bool) -> Verdict {
        for (i, s) in self.states().iter().enumerate() {
            if let Err(r) = self.graph.limits.poll() {
                return Verdict::Inconclusive(r);
            }
            if !self.open[i] && self.graph.terminal(i) && !allowed(s) {
                return Verdict::Violated(self.graph.path(i));
            }
        }
        self.unknown()
    }
    /// Look for a run that is fair and violates the formula, as [`Graph::check`]
    /// does. A counterexample is one of the whole model as well.
    ///
    /// Whether a class is enabled is often read off the steps of a state, so a
    /// run must not visit open states again and again. It may pass through them
    /// first. This does not matter if all classes come with
    /// [`Fairness::enabled`], or there are none.
    ///
    /// A run is infinite, so this finds a cycle or nothing. A finite path into a
    /// bad state needs none: see [`invariant`](Self::invariant).
    pub fn check(
        &self,
        p: &Formula<M::State, M::Action>,
        fs: &[Fairness<M::State, M::Action>],
    ) -> Verdict {
        let run = || {
            let g = &self.graph;
            let f = g.flatten(p)?;
            let mut tables = g.fair_tables(fs)?;
            if derived(fs) {
                // A strong class that is never taken: no fair run visits the
                // states that enable it infinitely often.
                tables.fair.push(kernel::Class {
                    strong: true,
                    enabled: self.open.clone(),
                    taken: vec![false; g.stats.edges],
                });
            }
            let v = g.refute(&tables, &f, &g.product_limits())?;
            if let Verdict::Violated(t) = &v
                && (!self.fair(t, fs) || self.holds(t, p) != Some(false))
            {
                return Err(Reason::Internal(
                    "counterexample failed semantic check".into(),
                ));
            }
            Ok(self.only(v))
        };
        run().unwrap_or_else(Verdict::Inconclusive)
    }
    /// See [`Graph::connected`].
    pub fn connected(&self, t: &Trace) -> bool {
        self.graph.connected(t)
    }
    /// See [`Graph::fair`]. False if it depends on steps that may be missing.
    pub fn fair(&self, t: &Trace, fs: &[Fairness<M::State, M::Action>]) -> bool {
        self.graph.fair(t, fs) && !(derived(fs) && t.cycle.iter().any(|&(s, _)| self.open[s]))
    }
    /// See [`Graph::holds`].
    pub fn holds(&self, t: &Trace, p: &Formula<M::State, M::Action>) -> Option<bool> {
        self.graph.holds(t, p)
    }
}
impl<M: Model> Partial<'_, M>
where
    M::State: Eq,
    M::Action: Clone + PartialEq,
{
    /// See [`Graph::replay`].
    pub fn replay(&self, t: &Trace) -> bool {
        self.graph.replay(t)
    }
}
impl<M: Model> Partial<'_, M>
where
    M::State: std::fmt::Debug,
    M::Action: std::fmt::Debug,
{
    /// See [`Graph::display`].
    pub fn display(&self, t: &Trace) -> Option<String> {
        self.graph.display(t)
    }
    /// See [`Graph::trace_json`].
    pub fn trace_json(&self, t: &Trace) -> Option<serde_json::Value> {
        self.graph.trace_json(t)
    }
}
