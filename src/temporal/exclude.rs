//! Every group of violations of a temporal property, by excluding those found.
//! See docs/temporal/violations.md.
use super::*;

type Name<'a, M, K> = dyn Fn(&Graph<'_, M>, &Trace) -> K + 'a;
type Member<'a, S, A, K> = dyn Fn(&[K]) -> Formula<S, A> + 'a;
/// How to sort infinite runs into groups: a function of the counterexample, and
/// the same as a formula, so that the checker can leave out groups it has found.
pub struct Rule<'a, M: Model, K> {
    name: Box<Name<'a, M, K>>,
    member: Box<Member<'a, M::State, M::Action, K>>,
}
impl<'a, M: Model, K> Rule<'a, M, K> {
    /// `member(keys)` has to hold on exactly the runs whose key is in `keys`.
    ///
    /// Each counterexample is tested for this. That does not find a formula that
    /// also holds on runs with other keys, and those would then be missed.
    /// Prefer one formula with a set in its predicates, as the ready-made rules
    /// have, to a disjunction. The product can grow exponentially with the latter.
    pub fn new(
        name: impl Fn(&Graph<'_, M>, &Trace) -> K + 'a,
        member: impl Fn(&[K]) -> Formula<M::State, M::Action> + 'a,
    ) -> Self {
        Self {
            name: Box::new(name),
            member: Box::new(member),
        }
    }
}
impl<M: Model, K: Clone + Hash + Eq + 'static> Rule<'_, M, Option<K>>
where
    M::State: 'static,
    M::Action: 'static,
{
    /// By the first step that passes the test, named by `kind`. `None` is for
    /// runs without such a step. The action is `None` on a silent step.
    pub fn first_step(
        test: impl Fn(&M::State, Option<&M::Action>, &M::State) -> bool + 'static,
        kind: impl Fn(&M::State, Option<&M::Action>, &M::State) -> K + 'static,
    ) -> Self {
        let kind = Arc::new(move |s: &_, a: Option<&_>, t: &_| {
            // The key of a step, if it is one of those looked for.
            test(s, a, t).then(|| kind(s, a, t))
        });
        let by = kind.clone();
        Self::new(
            move |g, t| {
                t.prefix.iter().chain(&t.cycle).find_map(|&(s, k)| {
                    let e = &g.out[s][k];
                    by(&g.states[s], e.action.as_ref(), &g.states[e.to])
                })
            },
            move |keys| {
                let known: std::collections::HashSet<K> = keys.iter().flatten().cloned().collect();
                let (one, two) = (kind.clone(), kind.clone());
                let other = !Formula::step("such a step", move |s, a, t| one(s, a, t).is_some());
                let found = Formula::step("a known step", move |s, a, t| {
                    two(s, a, t).is_some_and(|k| known.contains(&k))
                });
                if keys.contains(&None) {
                    other.weak_until(found)
                } else {
                    other.until(found)
                }
            },
        )
    }
    /// By the step that first breaks an invariant, that is, leads from a state
    /// where `ok` holds to one where it fails. `None` is for runs without one.
    pub fn first_break(
        ok: impl Fn(&M::State) -> bool + 'static,
        kind: impl Fn(&M::State, Option<&M::Action>, &M::State) -> K + 'static,
    ) -> Self {
        Self::first_step(move |s, _, t| ok(s) && !ok(t), kind)
    }
    /// By where the run ends up: the `kind` that all states have from some point
    /// on. `None` is for runs in which it changes forever.
    pub fn settles(kind: impl Fn(&M::State) -> K + 'static) -> Self {
        let kind = Arc::new(kind);
        let by = kind.clone();
        Self::new(
            move |g, t| {
                let mut kinds = t.cycle.iter().map(|&(s, _)| by(&g.states[s]));
                let first = kinds.next()?;
                kinds.all(|k| k == first).then_some(first)
            },
            move |keys| {
                let known: std::collections::HashSet<K> = keys.iter().flatten().cloned().collect();
                let (one, two) = (kind.clone(), kind.clone());
                let stays = Formula::step("a known kind stays", move |s, _, t| {
                    let k = one(s);
                    known.contains(&k) && k == one(t)
                });
                let settled = stays.always().eventually();
                if keys.contains(&None) {
                    let changes =
                        Formula::step("the kind changes", move |s, _, t| two(s) != two(t));
                    settled.or(changes.eventually().always())
                } else {
                    settled
                }
            },
        )
    }
}

/// The groups found so far, and what the rule needs to go on.
struct Search<'r, 'a, 'g, 'm, M: Model, K> {
    graph: &'g Graph<'m, M>,
    p: &'r Formula<M::State, M::Action>,
    fs: &'r [Fairness<M::State, M::Action>],
    rule: &'r Rule<'a, M, K>,
    max: usize,
    keys: Vec<K>,
    groups: violations::Groups<K>,
}
impl<M: Model, K: Clone + Hash + Eq> Search<'_, '_, '_, '_, M, K> {
    /// Add a checked counterexample. False if it would be a group too many.
    fn admit(&mut self, t: Trace) -> Result<bool, Reason> {
        let key = (self.rule.name)(self.graph, &t);
        if !self.keys.contains(&key) {
            if self.keys.len() >= self.max {
                return Ok(false);
            }
            self.keys.push(key.clone());
            if self.graph.holds(&t, &(self.rule.member)(&self.keys)) != Some(true) {
                let m = "the formula of the rule does not cover a run it names";
                return Err(Reason::Invalid(m.into()));
            }
        }
        self.groups.add_shorter(key, t);
        Ok(true)
    }
    /// Ask for a violation outside the groups found, until there is none.
    fn exhaust(
        &mut self,
        mut check: impl FnMut(&Formula<M::State, M::Action>) -> Verdict,
        propose: impl FnOnce(&mut Self) -> Result<bool, Reason>,
    ) -> Result<Coverage, Reason> {
        let mut propose = Some(propose);
        loop {
            let known = (!self.keys.is_empty()).then(|| (self.rule.member)(&self.keys));
            let wider = known.iter().fold(self.p.clone(), |p, q| p.or(q.clone()));
            let t = match check(&wider) {
                Verdict::Verified => return Ok(Coverage::Complete),
                Verdict::Violated(t) => t,
                Verdict::Inconclusive(r) => return Err(r),
                v => return Err(Reason::Internal(format!("unexpected verdict {v:?}"))),
            };
            let fails = |q| self.graph.holds(&t, q) == Some(false);
            if !self.graph.fair(&t, self.fs) || !fails(self.p) || !known.iter().all(fails) {
                let m = "counterexample failed semantic check";
                return Err(Reason::Internal(m.into()));
            }
            let before = self.keys.len();
            if !self.admit(t)? {
                return Ok(Coverage::AtLeast);
            }
            // Otherwise this could go on forever.
            if self.keys.len() == before {
                let m = "the rule names a run that its formula does not cover";
                return Err(Reason::Invalid(m.into()));
            }
            if let Some(propose) = propose.take()
                && !propose(self)?
            {
                return Ok(Coverage::AtLeast);
            }
        }
    }
}

impl<'m, M: Model> Graph<'m, M> {
    /// Every group of violations of a temporal property, or `max` of them.
    ///
    /// Checks the property. If it fails, takes the groups that
    /// [`Graph::sample_violations`] sees, and checks again, now allowing all
    /// runs of the groups found, until there is no further violation. All these
    /// checks are [`Graph::check`]. So [`Coverage::Complete`] rests on the
    /// verified kernel and on the rule: every fair run that violates the
    /// property has one of the keys. The workers serve the sampling only.
    pub fn all_violations<K: Clone + Hash + Eq>(
        &self,
        p: &Formula<M::State, M::Action>,
        fs: &[Fairness<M::State, M::Action>],
        rule: &Rule<'_, M, K>,
        max: usize,
        workers: usize,
    ) -> Violations<K> {
        let assuming = self.assuming(fs);
        self.exclude(
            p,
            fs,
            rule,
            max,
            |p| assuming.check(p),
            |search| {
                let mut room = true;
                let sampled = self.each_violation(p, fs, workers, &mut |t| {
                    room = room && search.admit(t)?;
                    Ok(())
                });
                match sampled {
                    // The checks need less and can go on without it.
                    Ok(()) | Err(Reason::Product | Reason::Memory) => Ok(room),
                    Err(r) => Err(r),
                }
            },
        )
    }
    /// [`Graph::all_violations`] with another checker and without sampling, so
    /// with one check more than there are groups. The checker has to decide the
    /// formula on this graph under the same fairness assumptions. Its
    /// counterexamples are checked here. Its `Verified` is taken at its word.
    pub fn all_violations_with<K: Clone + Hash + Eq>(
        &self,
        p: &Formula<M::State, M::Action>,
        fs: &[Fairness<M::State, M::Action>],
        rule: &Rule<'_, M, K>,
        max: usize,
        check: impl FnMut(&Formula<M::State, M::Action>) -> Verdict,
    ) -> Violations<K> {
        self.exclude(p, fs, rule, max, check, |_| Ok(true))
    }
    fn exclude<'g, 'r, 'a, K: Clone + Hash + Eq>(
        &'g self,
        p: &'r Formula<M::State, M::Action>,
        fs: &'r [Fairness<M::State, M::Action>],
        rule: &'r Rule<'a, M, K>,
        max: usize,
        check: impl FnMut(&Formula<M::State, M::Action>) -> Verdict,
        propose: impl FnOnce(&mut Search<'r, 'a, 'g, 'm, M, K>) -> Result<bool, Reason>,
    ) -> Violations<K> {
        let mut search = Search {
            graph: self,
            p,
            fs,
            rule,
            max,
            keys: vec![],
            groups: violations::Groups::new(),
        };
        let end = search.exhaust(check, propose);
        search.groups.finish(end)
    }
}
