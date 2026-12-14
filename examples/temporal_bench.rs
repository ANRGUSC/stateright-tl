//! Reproducible comparison against an upstream checkout. See validation/bench.py.
use stateright::{Checker, Model, Property};
use std::time::Instant;
struct Ring(usize);
impl Model for Ring {
    type State = usize;
    type Action = usize;
    fn init_states(&self) -> Vec<usize> {
        vec![0]
    }
    fn actions(&self, _: &usize, out: &mut Vec<usize>) {
        out.extend([1, 2])
    }
    fn next_state(&self, s: &usize, a: usize) -> Option<usize> {
        Some((s * 2 + a) % self.0)
    }
    fn properties(&self) -> Vec<Property<Self>> {
        vec![Property::always("range", |m, s| *s < m.0)]
    }
}
fn main() {
    let args: Vec<_> = std::env::args().collect();
    let n = args[2].parse().unwrap();
    let m = Ring(n);
    let now = Instant::now();
    match args[1].as_str() {
        "safety" => {
            let c = m.checker().threads(1).spawn_bfs().join();
            c.assert_properties();
            assert_eq!(c.unique_state_count(), n);
        }
        #[cfg(feature = "temporal")]
        kind => {
            use stateright::temporal::*;
            let g = if kind == "parallel" {
                Graph::parallel(&m, Mode::Terminal, Limits::default(), 4)
            } else {
                Graph::explore(&m, Mode::Terminal, Limits::default())
            }
            .unwrap();
            assert_eq!(g.stats().states, n);
            let build = now.elapsed();
            let v = match kind {
                "ltl" => g.check(
                    &Formula::state("range", move |s| *s < n)
                        .eventually()
                        .always(),
                    &[],
                ),
                "fair" => g.fair_eventually(
                    |s| *s == n - 1,
                    &[Fairness::weak("left", |_, a, _| *a == 1)],
                ),
                _ => g.eventually(|s| *s == n - 1),
            };
            assert!(!matches!(v, Verdict::Inconclusive(_)));
            if kind == "ltl" {
                assert_eq!(v, Verdict::Verified)
            }
            print!("{:.3} ", build.as_secs_f64() * 1000.);
        }
        #[cfg(not(feature = "temporal"))]
        _ => panic!("enable temporal"),
    }
    let rss = std::fs::read_to_string("/proc/self/status").unwrap();
    let kib = rss
        .lines()
        .find(|l| l.starts_with("VmHWM"))
        .unwrap()
        .split_whitespace()
        .nth(1)
        .unwrap();
    println!("{:.3} {}", now.elapsed().as_secs_f64() * 1000., kib)
}
