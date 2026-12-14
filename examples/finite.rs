//! JSON-lines adapter for differential tests. See validation/compare.py.
use serde::Deserialize;
use stateright::{temporal::*, Model};
use std::io::{self, BufRead};
#[derive(Deserialize)]
struct Case {
    init: Vec<usize>,
    edges: Vec<(usize, usize, usize)>,
    p: Vec<usize>,
}
impl Model for Case {
    type State = usize;
    type Action = (usize, usize);
    fn init_states(&self) -> Vec<usize> {
        self.init.clone()
    }
    fn actions(&self, s: &usize, a: &mut Vec<Self::Action>) {
        a.extend(self.edges.iter().filter(|e| e.0 == *s).map(|e| (e.1, e.2)))
    }
    fn next_state(&self, _: &usize, a: Self::Action) -> Option<usize> {
        Some(a.1)
    }
}
fn main() {
    for line in io::stdin().lock().lines() {
        let m: Case = serde_json::from_str(&line.unwrap()).unwrap();
        let g = Graph::explore(&m, Mode::Tlc, Limits::default()).unwrap();
        let v = g.eventually(|s| m.p.contains(s));
        if let Verdict::Violated(t) = &v {
            assert!(g.replay(t) && !t.cycle.is_empty())
        }
        println!("{}", serde_json::to_string(&v).unwrap());
    }
}
