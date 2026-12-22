use crate::bfs::{bfs as reference, Verdict};
use crate::models::{Kind::*, Proto, Raft, Reno, Small};
use crate::plan::{plan, remaining_ms, Limits, Outcome, Rule};
use crate::probe::{bfs, Control, Progress, Sample};
use crate::smt::Encoding;
use std::sync::Arc;
use std::time::Duration;

const KINDS: [crate::models::Kind; 5] = [Ack, Allocation, Queue, Monitor, Lock];
const FREE: Limits = Limits {
    smt_ms: 20_000,
    states: usize::MAX,
};
const RULES: [Rule; 5] = [
    Rule::Never,
    Rule::Delay(0.0),
    Rule::Delay(2.0),
    Rule::Cost {
        est: 5.0,
        trust: 0.0,
    },
    Rule::Cost {
        est: 5.0,
        trust: 0.25,
    },
];

fn go<const N: usize, P: Proto<N>>(
    p: &P,
    depth: usize,
    rule: Rule,
    pause: bool,
    limits: &Limits,
) -> Outcome {
    plan(p, depth, Encoding::parse("nfsqo"), rule, pause, limits)
}

/// The probed BFS gives the reference verdict and state count at every bound, and
/// every rule agrees. Unsafe verdicts have been replayed natively by `witness`.
fn agree<const N: usize, P: Proto<N>>(p: &P, depth: usize) -> bool {
    let mut unsafe_seen = false;
    for d in 1..=depth {
        let expect = reference(p, Some(d), &Default::default());
        let mut seen = Progress::default();
        let got = bfs(p, d, usize::MAX, &Default::default(), |s| seen = s.clone());
        assert_eq!(got, expect);
        let series = seen.samples;
        assert!(series.iter().all(|s| s.expanded <= s.unique));
        assert!(series.windows(2).all(|w| w[0].expanded <= w[1].expanded));
        let safe = matches!(expect, Verdict::Safe { .. });
        for (rule, pause) in RULES.iter().flat_map(|&r| [(r, false), (r, true)]) {
            let v = go(p, d, rule, pause, &FREE).verdict;
            let ok = match v {
                Verdict::Safe { .. } => safe,
                Verdict::Unsafe(_) => !safe,
                Verdict::Unknown(_) => false,
            };
            assert!(ok, "{rule:?} {pause} depth {d}: {v:?} vs {expect:?}");
        }
        unsafe_seen |= !safe;
    }
    unsafe_seen
}
#[test]
fn every_rule_agrees_with_plain_bfs_and_catches_mutants() {
    for mutant in [false, true] {
        for kind in KINDS {
            assert_eq!(agree(&Small::new(kind, 3, mutant), 5), mutant);
        }
        assert_eq!(agree(&Raft { size: 64, mutant }, 3), mutant);
        assert_eq!(agree(&Reno { size: 64, mutant }, 3), mutant);
    }
}

fn known(o: &Outcome, winner: &str) {
    assert!(matches!(o.verdict, Verdict::Safe { .. }), "{:?}", o.verdict);
    assert_eq!(o.winner, winner);
}
#[test]
fn an_inconclusive_engine_never_decides() {
    // 1 ms is far too short for this query, and the BFS takes far longer than that.
    let p = Small::new(Allocation, 9, false);
    let short = Limits {
        smt_ms: 1,
        states: usize::MAX,
    };
    let capped = Limits {
        smt_ms: 20_000,
        states: 500,
    };
    let both = Limits {
        smt_ms: 1,
        states: 500,
    };
    for pause in [false, true] {
        for rule in RULES {
            // SMT gives up: BFS resumes if it was paused, and decides.
            known(&go(&p, 9, rule, pause, &short), "bfs");
            // BFS gives up: SMT starts even under Rule::Never, and decides.
            let o = go(&p, 9, rule, pause, &capped);
            known(&o, "smt");
            assert!(o.smt_started.is_some());
            // Both give up.
            let o = go(&p, 9, rule, pause, &both);
            assert!(matches!(o.verdict, Verdict::Unknown(_)), "{:?}", o.verdict);
            assert_eq!(o.winner, "none");
        }
        // The same faults on a violating model: any verdict must be the violation.
        let bad = Small::new(Allocation, 9, true);
        for (limits, rule) in [&short, &capped, &both]
            .into_iter()
            .flat_map(|l| RULES.map(|r| (l, r)))
        {
            let v = go(&bad, 9, rule, pause, limits).verdict;
            assert!(!matches!(v, Verdict::Safe { .. }), "{v:?}");
        }
    }
}

#[test]
fn pausing_or_cancelling_at_any_moment_is_sound() {
    for mutant in [false, true] {
        let p = Small::new(Allocation, 7, mutant);
        let expect = reference(&p, Some(7), &Default::default());
        for us in (0..4000).step_by(100) {
            for cancel in [false, true] {
                let control = Arc::new(Control::default());
                let other = control.clone();
                let t = std::thread::spawn(move || {
                    std::thread::sleep(Duration::from_micros(us));
                    other.pause(true);
                    std::thread::sleep(Duration::from_micros(500));
                    if cancel {
                        other.cancel()
                    } else {
                        other.pause(false)
                    }
                });
                let v = bfs(&p, 7, usize::MAX, &control, |_| ());
                let interrupted = cancel && matches!(v, Verdict::Unknown(_));
                assert!(v == expect || interrupted, "{v:?}");
                t.join().unwrap();
            }
        }
    }
}

/// Recorded layer sizes equal the state counts of separate runs to each bound.
#[test]
fn layer_sizes_are_exact() {
    let p = Small::new(Allocation, 10, false);
    let mut seen = Progress::default();
    bfs(&p, 10, usize::MAX, &Default::default(), |s| {
        seen = s.clone()
    });
    assert!(seen.closed.len() > 6);
    for (k, &n) in seen.closed.iter().enumerate().skip(1) {
        let v = reference(&p, Some(k), &Default::default());
        assert!(matches!(v, Verdict::Safe { states: Some(s), .. } if s == n));
    }
}

/// Exact progress halfway through layer k, at 1 ms per 100 expansions.
fn halfway(layers: &[usize], k: usize) -> Progress {
    let total = |n: usize| layers[..n].iter().sum::<usize>();
    let sample = |k: usize, tenths: usize| {
        let expanded = total(k) + layers[k] * tenths / 10;
        Sample {
            ms: expanded as f64 / 100.0,
            unique: total(k + 1) + layers[k + 1] * tenths / 10,
            generated: 0,
            expanded,
        }
    };
    let points = (0..=k).flat_map(|j| (0..10).map(move |t| (j, t)));
    let samples = points.filter(|&p| p <= (k, 5)).map(|(j, t)| sample(j, t));
    Progress {
        samples: samples.collect(),
        closed: (1..=k + 1).map(total).collect(),
    }
}
#[test]
fn prediction_uses_growth_bound_and_price() {
    let tree: Vec<usize> = (0..14).map(|d| 1 << d).collect();
    let seen = halfway(&tree, 7);
    for bound in [8, 10, 12] {
        // Half of layer 7 is left, then layers 8 to bound - 1.
        let truth = (64 + (1 << bound) - (1 << 8)) as f64 / 100.0;
        let got = remaining_ms(&seen, bound);
        assert!((got / truth - 1.0).abs() < 0.02, "{got} vs {truth}");
    }
    assert_eq!(remaining_ms(&seen, 7), 0.0);
    // Growth that halves with every layer dies out, whatever the bound is.
    let bell = [
        1, 64, 2048, 32768, 262144, 1048576, 2097152, 2097152, 1048576,
    ];
    let got = remaining_ms(&halfway(&bell, 3), 30);
    let truth = (bell[3] / 2 + bell[4..].iter().sum::<usize>()) as f64 / 100.0;
    assert!((0.7..2.0).contains(&(got / truth)), "{got} vs {truth}");
    // Many successors but no second layer: only the current one is left.
    let flat = halfway(&[1, 2000, 0], 1);
    assert_eq!(remaining_ms(&flat, 6), 10.0);
}
