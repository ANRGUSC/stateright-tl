use super::{Graph, Limits, Mode, Reason};
use crate::Model;
use std::collections::{HashMap, HashSet};
use std::hash::Hash;

/// A model adapter that maps initial states and every real target to a
/// permutation representative **before** graph interning. Actions keep their
/// original slots, even when several lead to the same representative.
///
/// Use [`Self::audit`] to check strong bisimulation for the observations used
/// by your queries. Calling [`Graph::explore`] directly on this adapter assumes
/// the same obligations. Never merge named processes referenced by predicates
/// or fairness classes without showing that those observations are preserved.
///
/// Use explicit temporal queries on the returned graph. This adapter does not
/// copy model-level property or fairness declarations. Traces and replay refer
/// to the quotient, so an action's process ID can denote a different concrete
/// process on the next step. See `docs/symmetry.md`.
pub struct Symmetry<'m, M, F> {
    model: &'m M,
    canonical: F,
}

impl<'m, M: Model, F: Fn(&M::State) -> M::State> Symmetry<'m, M, F> {
    /// The function must be deterministic and idempotent. Use
    /// [`crate::Representative::representative`] for an existing state implementation.
    pub fn new(model: &'m M, canonical: F) -> Self {
        Self { model, canonical }
    }

    fn normalize(&self, state: M::State) -> M::State {
        // Leave an excluded concrete state visible to Graph::intern, which
        // fails the entire exploration before looking up the state key.
        if self.model.within_boundary(&state) {
            (self.canonical)(&state)
        } else {
            state
        }
    }
}

impl<M: Model, F: Fn(&M::State) -> M::State> Model for Symmetry<'_, M, F>
where
    M::State: Eq,
{
    type State = M::State;
    type Action = M::Action;

    fn init_states(&self) -> Vec<Self::State> {
        self.model
            .init_states()
            .into_iter()
            .map(|s| self.normalize(s))
            .collect()
    }

    fn actions(&self, state: &Self::State, actions: &mut Vec<Self::Action>) {
        self.model.actions(state, actions)
    }

    fn next_state(&self, state: &Self::State, action: Self::Action) -> Option<Self::State> {
        self.model
            .next_state(state, action)
            .map(|s| self.normalize(s))
    }

    fn within_boundary(&self, state: &Self::State) -> bool {
        self.model.within_boundary(state) && (self.canonical)(state) == *state
    }

    fn format_action(&self, action: &Self::Action) -> String
    where
        Self::Action: std::fmt::Debug,
    {
        self.model.format_action(action)
    }
}

impl<M: Model, F: Fn(&M::State) -> M::State> Symmetry<'_, M, F>
where
    M::State: Eq + Clone + Hash,
    M::Action: Clone,
{
    /// Explore both graphs, then verify that the canonical map is a labelled
    /// bisimulation. Include every state observation (including explicit
    /// enabledness) in `state` and every step observation (including fairness
    /// membership) in `step`. A tuple or vector of truth values works well.
    /// Graph limits apply per graph. An incomplete audit returns an error.
    pub fn audit<S: Eq, T: Eq + Hash>(
        &self,
        mode: Mode,
        limits: Limits,
        state: impl Fn(&M::State) -> S,
        step: impl Fn(&M::State, Option<&M::Action>, &M::State) -> T,
    ) -> Result<Graph<'_, Self>, Reason> {
        let full = Graph::explore(self.model, mode, limits.clone())?;
        let reduced = Graph::explore(self, mode, limits.clone())?;
        let ids: HashMap<_, _> = reduced
            .states()
            .iter()
            .enumerate()
            .map(|(i, s)| (s, i))
            .collect();
        let mut image = Vec::with_capacity(full.states().len());
        for (i, s) in full.states().iter().enumerate() {
            limits.poll()?;
            let Some(&j) = ids.get(&(self.canonical)(s)) else {
                return Err(Reason::Invalid(format!(
                    "missing representative for state {i}"
                )));
            };
            if state(s) != state(&reduced.states()[j]) {
                return Err(Reason::Invalid(format!(
                    "state observation changed at state {i}"
                )));
            }
            image.push(j);
        }
        let roots: HashSet<_> = full.initial().iter().map(|&i| image[i]).collect();
        if roots != reduced.initial().iter().copied().collect() {
            return Err(Reason::Invalid("initial classes differ".into()));
        }

        // Compare sets in both directions. A repeated edge to the same class
        // may be redundant, but do not conflate a real step with a stutter.
        for (i, &j) in image.iter().enumerate() {
            let mut concrete = HashSet::new();
            for edge in full.edges(i) {
                limits.poll()?;
                let value = step(
                    &full.states()[i],
                    edge.action.as_ref(),
                    &full.states()[edge.to],
                );
                concrete.insert((image[edge.to], edge.action.is_some(), value));
            }
            let mut abstracted = HashSet::new();
            for edge in reduced.edges(j) {
                limits.poll()?;
                let value = step(
                    &reduced.states()[j],
                    edge.action.as_ref(),
                    &reduced.states()[edge.to],
                );
                abstracted.insert((edge.to, edge.action.is_some(), value));
            }
            if concrete != abstracted {
                return Err(Reason::Invalid(format!(
                    "outgoing observations or targets changed at state {i}"
                )));
            }
        }
        limits.poll()?;
        Ok(reduced)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::temporal::{Fairness, Formula, Verdict};
    type State = [bool; 4];

    #[derive(Default)]
    struct Replicas {
        block_zero: bool,
        exclude_zero: bool,
    }

    impl Model for Replicas {
        type State = State;
        type Action = usize;

        fn init_states(&self) -> Vec<State> {
            vec![[false; 4]]
        }

        fn actions(&self, _: &State, out: &mut Vec<usize>) {
            out.extend(usize::from(self.block_zero)..4);
        }

        fn next_state(&self, state: &State, i: usize) -> Option<State> {
            let mut target = *state;
            target[i] = true;
            (!state[i]).then_some(target)
        }

        fn within_boundary(&self, s: &State) -> bool {
            !self.exclude_zero || !s[0]
        }
    }

    fn canonical(s: &State) -> State {
        let mut result = *s;
        result.sort_unstable();
        result
    }

    fn done(s: &State) -> bool {
        *s == [true; 4]
    }

    #[test]
    fn audited_replica_quotient_preserves_queries_under_both_modes() {
        let m = Replicas::default();
        let symmetry = Symmetry::new(&m, canonical);
        for mode in [Mode::Terminal, Mode::Tlc] {
            let g = Graph::explore(&m, mode, Limits::default()).unwrap();
            let q = symmetry
                .audit(mode, Limits::default(), done, |_, a, _| a.is_some())
                .unwrap();
            assert_eq!((g.stats().states, q.stats().states), (16, 5));
            assert_eq!(q.edges(0).iter().filter(|e| e.to == 1).count(), 4);
            let eventually = Formula::state("done", done).eventually();
            let fair = [Fairness::weak("any write", |_, _, _| true)];
            assert_eq!(q.check(&eventually, &fair), Verdict::Verified);
            assert_eq!(g.check(&eventually, &fair), Verdict::Verified);
            assert_eq!(q.always_reachable(done), g.always_reachable(done));
            let Verdict::Witness(t) = q.reach(done) else {
                panic!("expected a complete trace")
            };
            assert_eq!(t.prefix.len(), 4);
            assert!(q.replay(&t));
            if mode == Mode::Tlc {
                let Verdict::Violated(t) = q.check(&eventually, &[]) else {
                    panic!("unfair stuttering permitted")
                };
                assert!(q.replay(&t));
            }
        }
    }

    #[test]
    fn audit_rejects_asymmetric_state_action_and_transition() {
        let m = Replicas::default();
        let q = Symmetry::new(&m, canonical);
        assert!(matches!(
            q.audit(Mode::Terminal, Limits::default(), |s| s[0], |_, _, _| ()),
            Err(Reason::Invalid(_))
        ));
        // Classifying "write replica zero" separately in a fairness class is unsound.
        assert!(matches!(
            q.audit(Mode::Tlc, Limits::default(), done, |_, a, _| a == Some(&0)),
            Err(Reason::Invalid(_))
        ));
        // Even an identity-independent step predicate may change if the
        // canonical target moves the updated bit to a different slot.
        assert!(matches!(
            q.audit(Mode::Terminal, Limits::default(), done, |_, a, t| a
                .is_some_and(|&i| t[i])),
            Err(Reason::Invalid(_))
        ));
        let broken = Replicas {
            block_zero: true,
            ..Default::default()
        };
        let first = |s: &State| {
            let mut target = canonical(s);
            target.reverse();
            target
        };
        assert!(matches!(
            Symmetry::new(&broken, first).audit(
                Mode::Terminal,
                Limits::default(),
                |_| (),
                |_, _, _| ()
            ),
            Err(Reason::Invalid(_))
        ));
    }

    #[test]
    fn bounds_and_rejected_states_are_never_hidden() {
        let m = Replicas::default();
        let limited = Limits {
            states: Some(5),
            ..Default::default()
        };
        let q = Symmetry::new(&m, canonical);
        assert!(Graph::explore(&q, Mode::Terminal, limited.clone()).is_ok());
        assert!(matches!(
            q.audit(Mode::Terminal, limited, done, |_, _, _| ()),
            Err(Reason::States)
        ));
        let invalid = Symmetry::new(&m, |s: &State| s.map(|b| !b));
        assert!(matches!(
            Graph::explore(&invalid, Mode::Terminal, Limits::default()),
            Err(Reason::Boundary)
        ));
        let bounded = Replicas {
            exclude_zero: true,
            ..Default::default()
        };
        let q = Symmetry::new(&bounded, canonical);
        assert!(matches!(
            Graph::explore(&q, Mode::Terminal, Limits::default()),
            Err(Reason::Boundary)
        ));
    }

    #[test]
    fn two_overlapping_writes_fit_below_ten_thousand_states() {
        // Two distinct values may reach seven interchangeable replicas in
        // any order. Each slot holds a bit mask of the writes received.
        struct Writes;
        impl Model for Writes {
            type State = [u8; 7];
            type Action = (usize, u8);
            fn init_states(&self) -> Vec<Self::State> {
                vec![[0; 7]]
            }
            fn actions(&self, s: &Self::State, out: &mut Vec<Self::Action>) {
                for (i, mask) in s.iter().enumerate() {
                    for bit in [1, 2] {
                        if mask & bit == 0 {
                            out.push((i, bit));
                        }
                    }
                }
            }
            fn next_state(&self, s: &Self::State, (i, bit): Self::Action) -> Option<Self::State> {
                let mut t = *s;
                t[i] |= bit;
                Some(t)
            }
        }
        let m = Writes;
        let q = Symmetry::new(&m, |s| {
            let mut t = *s;
            t.sort_unstable();
            t
        });
        let cap = Limits {
            states: Some(10_000),
            ..Default::default()
        };
        let mode = Mode::Terminal;
        let done = |s: &[u8; 7]| *s == [3; 7];
        let g = Graph::explore(&m, mode, Limits::default()).unwrap();
        assert_eq!(g.stats().states, 16_384);
        assert_eq!(g.always_reachable(done), Verdict::Verified);
        drop(g);
        assert!(matches!(
            Graph::explore(&m, mode, cap.clone()),
            Err(Reason::States)
        ));
        let audit = q
            .audit(mode, Limits::default(), done, |_, a, _| {
                a.map(|(_, bit)| *bit)
            })
            .unwrap();
        let reduced = Graph::explore(&q, mode, cap).unwrap();
        assert_eq!(reduced.stats(), audit.stats());
        assert_eq!(reduced.stats().states, 120);
        assert_eq!(reduced.always_reachable(done), Verdict::Verified);
    }
}
