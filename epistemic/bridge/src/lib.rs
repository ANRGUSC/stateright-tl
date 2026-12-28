//! Complete finite exploration without symmetry reduction or fairness filtering.
use stateright::Model;
use std::{collections::HashSet, hash::Hash};

pub fn reachable<M: Model>(model: &M) -> Vec<M::State>
where
    M::State: Clone + Hash + Eq,
{
    let mut seen = HashSet::new();
    let mut queue: Vec<_> = model
        .init_states()
        .into_iter()
        .filter(|s| model.within_boundary(s) && seen.insert(s.clone()))
        .collect();
    let mut i = 0;
    while i < queue.len() {
        for s in model.next_states(&queue[i]) {
            if model.within_boundary(&s) && seen.insert(s.clone()) {
                queue.push(s);
            }
        }
        i += 1;
    }
    queue
}

#[cfg(test)]
mod tests {
    use super::*;
    use srtl_epistemic::know;
    use stateright::{Property, Specification};
    struct Election;
    impl Model for Election {
        type State = (u8, u8);
        type Action = u8;
        fn init_states(&self) -> Vec<Self::State> {
            vec![(1, 0), (2, 0)]
        }
        fn actions(&self, s: &Self::State, a: &mut Vec<u8>) {
            a.extend([1, 2].into_iter().filter(|bit| s.1 & bit == 0));
        }
        fn next_state(&self, s: &Self::State, a: u8) -> Option<Self::State> {
            Some((s.0, s.1 | a))
        }
    }
    #[test]
    fn same_graph_different_observations() {
        let states = reachable(&Election);
        assert_eq!(states.len(), 8);
        for blind in [false, true] {
            let observed = |s: &(u8, u8)| {
                if s.1 & 1 == 0 {
                    0
                } else if blind {
                    3
                } else {
                    s.0 as usize
                }
            };
            let views: Vec<_> = states.iter().map(observed).collect();
            let p: Vec<_> = states.iter().map(|s| s.0 == 1).collect();
            let k = know(&views, &p);
            let nk = know(&views, &p.iter().map(|x| !*x).collect::<Vec<_>>());
            let local = |s: &(u8, u8)| s.1 != 3 || observed(s) == s.0 as usize;
            for (i, s) in states.iter().enumerate() {
                assert_eq!(local(s), s.1 != 3 || k[i] || nk[i]);
            }
            assert_eq!(states.iter().all(local), !blind);
            let props = [Property::always("identified", &local)];
            let report = Election.check(&Specification::new(&props));
            assert_eq!(
                report.verdict("identified"),
                if blind {
                    stateright::Verdict::Violated
                } else {
                    stateright::Verdict::Satisfied
                }
            );
        }
    }
}
