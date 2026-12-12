//! Matched temporal queries. Run via python3 validation/matched.py on Linux.
use stateright::{temporal::*, Model};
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
}

fn main() {
    let args: Vec<_> = std::env::args().collect();
    let n: usize = args[1].parse().unwrap();
    assert!(n >= 2 && n.is_multiple_of(2) && n <= usize::MAX / 2);
    let model = Ring(n);
    let start = Instant::now();
    let g = Graph::explore(&model, Mode::Terminal, Limits::default()).unwrap();
    let build = start.elapsed();
    assert_eq!(g.stats().states, n);
    let target = move |s: &usize| *s >= n / 2 - 1;
    let f = Formula::state("upper", target).eventually();
    let gf = f.clone().always();
    let fair = match args[3].as_str() {
        "wf" => vec![Fairness::weak("left", |_, a, _| *a == 1)],
        "none" => vec![],
        _ => panic!("expected wf or none"),
    };
    let now = Instant::now();
    let v = match args[2].as_str() {
        "special" => g.fair_eventually(target, &fair),
        "F" => g.check(&f, &fair),
        "GF" => g.check(&gf, &fair),
        _ => panic!("unknown query"),
    };
    let check = now.elapsed();
    // Below n/2 - 1 both successors strictly increase without wrapping.
    assert_eq!(v, Verdict::Verified);
    let status = std::fs::read_to_string("/proc/self/status").unwrap();
    let peak = status
        .lines()
        .find(|s| s.starts_with("VmHWM:"))
        .unwrap()
        .split_whitespace()
        .nth(1)
        .unwrap();
    println!(
        "{:.4} {:.4} {}",
        build.as_secs_f64() * 1000.,
        check.as_secs_f64() * 1000.,
        peak
    );
}
