// Exact, depth-free keys. An independent bounded traversal checks the final
// layer before stopping and never treats an interrupted search as success.
use crate::{Problem, Verdict};
use stateright::Model;
use std::{
    collections::HashMap,
    time::{Duration, Instant},
};

impl Model for Problem {
    type State = Vec<u64>;
    type Action = u64;
    fn init_states(&self) -> Vec<Self::State> {
        vec![self.initial.clone()]
    }
    fn actions(&self, _: &Self::State, out: &mut Vec<u64>) {
        out.extend(0..self.choices)
    }
    fn next_state(&self, s: &Self::State, a: u64) -> Option<Self::State> {
        (a < self.choices).then(|| self.step(s, a))
    }
}

pub fn solve(p: &Problem, depth: usize, timeout: Duration) -> Verdict {
    let start = Instant::now();
    let mut parents = vec![(0, 0)];
    let mut states = p.init_states();
    let mut seen = HashMap::from([(states[0].clone(), 0)]);
    let mut first = 0;
    for _ in 0..depth {
        let end = states.len();
        if first == end {
            break;
        }
        for at in first..end {
            for input in 0..p.choices {
                if input % 256 == 0 && (crate::cancelled() || start.elapsed() >= timeout) {
                    return Verdict::Unknown("BFS timeout".into());
                }
                let next = p.next_state(&states[at], input).unwrap();
                if p.is_bad(&next) {
                    let mut path = vec![input];
                    let mut i = at;
                    while i > 0 {
                        let (parent, action) = parents[i];
                        path.push(action);
                        i = parent
                    }
                    path.reverse();
                    return Verdict::Violation(path);
                }
                if let std::collections::hash_map::Entry::Vacant(v) = seen.entry(next.clone()) {
                    if states.len() >= 500_000 {
                        return Verdict::Unknown("BFS state limit".into());
                    }
                    v.insert(states.len());
                    parents.push((at, input));
                    states.push(next);
                }
            }
        }
        first = end;
    }
    Verdict::SafeThrough(depth)
}
