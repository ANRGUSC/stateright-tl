//! More than one violation from one run. See docs/temporal/violations.md.
use super::*;

#[cfg(doctest)]
#[doc = include_str!("../../docs/temporal/violations.md")]
struct Guide;

/// Source, action and target. The action is `None` on a silent step.
pub type Step<'g, S, A> = (&'g S, Option<&'g A>, &'g S);
/// Violations that a caller's rule gives the same key, with one example.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[non_exhaustive]
pub struct Group<K> {
    pub key: K,
    /// One violation of the group. It is a shortest one among those seen, except
    /// that a violation on its own comes before any that follows another.
    pub trace: Trace,
    /// How many violations were seen. What counts as one depends on the check.
    pub seen: usize,
    /// Every violation seen comes after an earlier one, so it may be a
    /// consequence and not a fault of its own.
    pub follows: bool,
}
/// What the groups of a result cover.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[non_exhaustive]
pub enum Coverage {
    /// Every violation belongs to one of the groups. No groups: none exists.
    Complete,
    /// There may be further groups.
    AtLeast,
    /// Interrupted. There may be further groups.
    Stopped(Reason),
}
/// Groups in the order in which they were found.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[non_exhaustive]
pub struct Violations<K> {
    pub groups: Vec<Group<K>>,
    pub coverage: Coverage,
}
impl<K> Violations<K> {
    /// No violation exists. An empty list alone does not say so.
    pub fn verified(&self) -> bool {
        self.groups.is_empty() && self.coverage == Coverage::Complete
    }
}

pub(super) struct Groups<K> {
    ids: HashMap<K, usize>,
    list: Vec<Group<K>>,
}
impl<K: Hash + Eq + Clone> Groups<K> {
    pub(super) fn new() -> Self {
        Self {
            ids: HashMap::new(),
            list: vec![],
        }
    }
    /// The trace is built only if the group is new.
    fn add(&mut self, key: K, follows: bool, trace: impl FnOnce() -> Trace) {
        if let Some(&i) = self.ids.get(&key) {
            self.list[i].seen += 1;
            return;
        }
        self.ids.insert(key.clone(), self.list.len());
        self.list.push(Group {
            key,
            trace: trace(),
            seen: 1,
            follows,
        });
    }
    pub(super) fn add_shorter(&mut self, key: K, trace: Trace) {
        let len = |t: &Trace| t.prefix.len() + t.cycle.len();
        if let Some(&i) = self.ids.get(&key) {
            let old = &mut self.list[i].trace;
            if len(&trace) < len(old) {
                *old = trace;
            }
            self.list[i].seen += 1;
        } else {
            self.add(key, false, || trace);
        }
    }
    pub(super) fn finish(self, end: Result<Coverage, Reason>) -> Violations<K> {
        Violations {
            groups: self.list,
            coverage: end.unwrap_or_else(Coverage::Stopped),
        }
    }
}

impl<M: Model> Graph<'_, M> {
    /// All violations of [`Graph::invariant`], grouped. One violation is one
    /// step from a state where `ok` holds to one where it fails. `by` names its
    /// group from source, action and target. The action is `None`, and source
    /// and target are equal, if an initial state fails.
    ///
    /// ```
    /// # use stateright::{Model, temporal::*};
    /// # struct Tank;
    /// # impl Model for Tank {
    /// #     type State = i8; type Action = &'static str;
    /// #     fn init_states(&self) -> Vec<i8> { vec![0] }
    /// #     fn actions(&self, s: &i8, out: &mut Vec<&'static str>) {
    /// #         if (0..3).contains(s) { out.extend(["fill", "drain"]) }
    /// #     }
    /// #     fn next_state(&self, s: &i8, a: &'static str) -> Option<i8> {
    /// #         Some(if a == "fill" { s + 1 } else { s - 1 })
    /// #     }
    /// # }
    /// let graph = Graph::explore(&Tank, Mode::Terminal, Limits::default()).unwrap();
    /// // `invariant` stops at one of these two.
    /// let all = graph.invariant_violations(|s| (0..3).contains(s), |_, action, _| action.copied());
    /// let keys: Vec<_> = all.groups.iter().map(|g| g.key.unwrap()).collect();
    /// assert_eq!(keys, ["drain", "fill"]);
    /// assert_eq!(all.coverage, Coverage::Complete);
    /// ```
    pub fn invariant_violations<K: Hash + Eq + Clone>(
        &self,
        ok: impl Fn(&M::State) -> bool,
        by: impl Fn(&M::State, Option<&M::Action>, &M::State) -> K,
    ) -> Violations<K> {
        self.broken_states(|_, s| ok(s), by)
    }
    /// All violations of [`Graph::deadlocks`], grouped. One violation is one
    /// step into a deadlock that `allowed` does not permit.
    pub fn deadlock_violations<K: Hash + Eq + Clone>(
        &self,
        allowed: impl Fn(&M::State) -> bool,
        by: impl Fn(&M::State, Option<&M::Action>, &M::State) -> K,
    ) -> Violations<K> {
        self.broken_states(|i, s| !self.terminal(i) || allowed(s), by)
    }
    /// All violations of [`Graph::step_invariant`], grouped. One violation is
    /// one step where `ok` fails.
    pub fn step_violations<K: Hash + Eq + Clone>(
        &self,
        ok: impl Fn(&M::State, &M::Action, &M::State) -> bool,
        by: impl Fn(&M::State, &M::Action, &M::State) -> K,
    ) -> Violations<K> {
        let mut groups = Groups::new();
        let bad = |i: usize, e: &Edge<M::Action>| {
            let (s, t) = (&self.states[i], &self.states[e.to]);
            let a = e.action.as_ref()?;
            (!ok(s, a, t)).then(|| by(s, a, t))
        };
        let end = self.scan(&mut groups, |_| None, |_| true, bad);
        groups.finish(end)
    }
    fn broken_states<K: Hash + Eq + Clone>(
        &self,
        ok: impl Fn(usize, &M::State) -> bool,
        by: impl Fn(&M::State, Option<&M::Action>, &M::State) -> K,
    ) -> Violations<K> {
        let mut groups = Groups::new();
        let mut good = Vec::with_capacity(self.states.len());
        for (i, s) in self.states.iter().enumerate() {
            if let Err(r) = self.limits.poll() {
                return groups.finish(Err(r));
            }
            good.push(ok(i, s));
        }
        let end = self.scan(
            &mut groups,
            |i| (!good[i]).then(|| by(&self.states[i], None, &self.states[i])),
            |i| good[i],
            |i, e| {
                (!good[e.to]).then(|| by(&self.states[i], e.action.as_ref(), &self.states[e.to]))
            },
        );
        groups.finish(end)
    }
    /// Visit each bad step whose source counts. First breadth first over good
    /// steps only, which gives a shortest trace without an earlier violation.
    /// Then the steps that only a run with an earlier violation can take.
    fn scan<K: Hash + Eq + Clone>(
        &self,
        groups: &mut Groups<K>,
        bad_root: impl Fn(usize) -> Option<K>,
        source: impl Fn(usize) -> bool,
        bad: impl Fn(usize, &Edge<M::Action>) -> Option<K>,
    ) -> Result<Coverage, Reason> {
        let mut parent: Vec<Option<Hop>> = vec![None; self.states.len()];
        let mut seen = vec![false; self.states.len()];
        let mut queue = vec![];
        for &i in &self.roots {
            match bad_root(i) {
                Some(key) => groups.add(key, false, || self.path(i)),
                None => {
                    seen[i] = true;
                    queue.push(i)
                }
            }
        }
        let mut next = 0;
        while next < queue.len() {
            self.limits.poll()?;
            let i = queue[next];
            next += 1;
            for (k, e) in self.out[i].iter().enumerate() {
                if let Some(key) = bad(i, e) {
                    groups.add(key, false, || walk(&parent, i, k));
                } else if !seen[e.to] {
                    seen[e.to] = true;
                    parent[e.to] = Some((i, k));
                    queue.push(e.to);
                }
            }
        }
        for (i, row) in self.out.iter().enumerate() {
            self.limits.poll()?;
            if seen[i] || !source(i) {
                continue;
            }
            for (k, e) in row.iter().enumerate() {
                if let Some(key) = bad(i, e) {
                    groups.add(key, true, || walk(&self.parent, i, k));
                }
            }
        }
        Ok(Coverage::Complete)
    }

    /// An overview of the violations of a temporal property, grouped by `by`.
    ///
    /// Looks for one violation in each strongly connected component of the
    /// product with the formula, so one violation here is one such component.
    /// Different faults in one component yield a single group, so this can miss
    /// groups and [`Coverage`] is [`AtLeast`](Coverage::AtLeast) if it finds any.
    ///
    /// The search is that of [`Graph::check_parallel`] and not verified. Each
    /// trace is checked with [`Graph::fair`] and [`Graph::holds`] before `by`
    /// sees it. If there is none, [`Graph::check`] decides, and only its
    /// `Verified` gives [`Complete`](Coverage::Complete).
    pub fn sample_violations<K: Hash + Eq + Clone>(
        &self,
        p: &Formula<M::State, M::Action>,
        fs: &[Fairness<M::State, M::Action>],
        workers: usize,
        by: impl Fn(&Trace) -> K,
    ) -> Violations<K> {
        let mut groups = Groups::new();
        let mut found = |t: Trace| {
            groups.add_shorter(by(&t), t);
            Ok(())
        };
        let end = self.each_violation(p, fs, workers, &mut found);
        let end = end.and_then(|()| {
            if !groups.list.is_empty() {
                return Ok(Coverage::AtLeast);
            }
            match self.check(p, fs) {
                Verdict::Verified => Ok(Coverage::Complete),
                Verdict::Violated(t) => {
                    groups.add_shorter(by(&t), t);
                    Ok(Coverage::AtLeast)
                }
                Verdict::Inconclusive(r) => Err(r),
                v => Err(Reason::Internal(format!("unexpected verdict {v:?}"))),
            }
        });
        groups.finish(end)
    }
    /// The first step of a trace that passes the test. Useful to name a group
    /// after the action that broke something.
    pub fn first_step(
        &self,
        t: &Trace,
        test: impl Fn(&M::State, Option<&M::Action>, &M::State) -> bool,
    ) -> Option<Step<'_, M::State, M::Action>> {
        t.prefix
            .iter()
            .chain(&t.cycle)
            .map(|&(s, k)| {
                let e = &self.out[s][k];
                (&self.states[s], e.action.as_ref(), &self.states[e.to])
            })
            .find(|&(s, a, n)| test(s, a, n))
    }
}
/// The way to state `i` by parents, then its step `k`.
fn walk(parent: &[Option<Hop>], mut i: usize, k: usize) -> Trace {
    let mut prefix = vec![(i, k)];
    while let Some(step) = parent[i] {
        prefix.push(step);
        i = step.0;
    }
    prefix.reverse();
    Trace {
        start: i,
        prefix,
        cycle: vec![],
    }
}
