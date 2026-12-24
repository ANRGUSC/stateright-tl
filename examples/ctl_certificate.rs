//! Run with `cargo run --features temporal --example ctl_certificate > Instance.lean`.
//! In verification/, compile BranchCTL.lean and run Lean on the generated module.
use stateright::Model;
use stateright::temporal::{Ctl, Graph, Limits, Mode};

struct Retry;
impl Model for Retry {
    type State = u8;
    type Action = u8;
    fn init_states(&self) -> Vec<u8> {
        vec![0]
    }
    fn actions(&self, s: &u8, out: &mut Vec<u8>) {
        if *s == 0 {
            out.extend([0, 1]);
        }
    }
    fn next_state(&self, _: &u8, a: u8) -> Option<u8> {
        Some(a)
    }
}

fn main() {
    let g = Graph::explore(&Retry, Mode::Terminal, Limits::default()).unwrap();
    let done = Ctl::state("done", |&s| s == 1);
    let f = done.clone().ef().ag().and(!done.af());
    let problem = g.ctl_problem(&f).unwrap();
    let cert = g.ctl_certificate(&f).unwrap();
    assert!(problem.satisfies(&cert).unwrap());
    print!("{}", problem.lean_source(&cert).unwrap());
}
