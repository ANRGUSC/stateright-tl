//! When to start SMT next to a running BFS, and the live scheduler using that rule.
use crate::bfs::Verdict;
use crate::models::Proto;
use crate::probe::{self, Control, Progress};
use crate::smt::{smt, Encoding, Gate};
use std::sync::atomic::{AtomicBool, Ordering::Relaxed};
use std::sync::{mpsc, Arc};
use std::time::{Duration, Instant};

#[derive(Clone, Copy, Debug)]
pub enum Rule {
    Never,
    /// Fixed head start. With `ms` set to an estimate of SMT time this is ski rental.
    Delay(f64),
    /// Start once the predicted remaining BFS time exceeds the SMT estimate, but not
    /// before `trust * est` ms, and in any case after `est / trust` ms.
    Cost {
        est: f64,
        trust: f64,
    },
}
impl Rule {
    pub fn parse(s: &str) -> Self {
        let parts: Vec<&str> = s.split(':').collect();
        let num = |i: usize| parts[i].parse().expect("bad rule");
        match parts[0] {
            "never" => Self::Never,
            "delay" => Self::Delay(num(1)),
            "cost" => Self::Cost {
                est: num(1),
                trust: num(2),
            },
            _ => panic!("unknown rule {s}"),
        }
    }
    pub fn fires(&self, seen: &Progress, bound: usize) -> bool {
        let t = seen.samples.last().unwrap().ms;
        match *self {
            Self::Never => false,
            Self::Delay(ms) => ms == 0.0 || t >= ms,
            Self::Cost { est, trust } => {
                trust * t >= est || t >= trust * est && remaining_ms(seen, bound) > est
            }
        }
    }
}

/// Extrapolates BFS to `bound` from the samples so far. No fitted constants.
///
/// Work is counted in expanded states, priced at the recent time per expansion, which
/// already contains the branching factor and the cost of duplicate successors. A layer
/// is followed by one `growth` times larger, where growth is new states per expansion.
/// If growth fell since the previous layer it keeps falling by the same ratio.
pub fn remaining_ms(seen: &Progress, bound: usize) -> f64 {
    let (samples, closed) = (&seen.samples, &seen.closed);
    let last = *samples.last().unwrap();
    // The layer being expanded holds the states at distance k. States at distance
    // `bound` are not expanded.
    let k = closed.iter().position(|&c| c > last.expanded);
    let Some(k) = k.filter(|&k| k > 0 && k < bound) else {
        return 0.0; // nothing learned yet, or nothing left
    };
    let recent = samples.iter().rfind(|s| s.ms <= last.ms / 2.0).unwrap();
    let done = (last.expanded - recent.expanded).max(1);
    let price = (last.ms - recent.ms) / done as f64;

    let before = if k > 1 { closed[k - 2] } else { 0 };
    let old = (closed[k] - closed[k - 1]) as f64 / (closed[k - 1] - before) as f64;
    let found = last.unique.saturating_sub(closed[k]) as f64;
    let mut growth = match last.expanded - closed[k - 1] {
        0 => old,
        n => found / n as f64,
    };
    let decay = (growth / old).min(1.0);
    let rest = (closed[k] - last.expanded) as f64;
    let mut next = found + growth * rest;
    let mut work = rest;
    for _ in k + 1..bound {
        work += next;
        growth *= decay;
        next *= growth;
        if next < 1.0 || work > 1e12 {
            break;
        }
    }
    work * price
}

pub struct Limits {
    pub smt_ms: u32,
    pub states: usize,
}
pub struct Outcome {
    pub verdict: Verdict,
    pub winner: &'static str,
    pub decided: Duration,
    pub smt_started: Option<Duration>,
}
fn conclusive(v: &Verdict) -> bool {
    !matches!(v, Verdict::Unknown(_))
}

/// Ends the interrupt loop even if the SMT thread unwinds.
struct SetOnDrop<'a>(&'a AtomicBool);
impl Drop for SetOnDrop<'_> {
    fn drop(&mut self) {
        self.0.store(true, Relaxed);
    }
}

enum Event {
    Start,
    Done(Verdict, Duration),
}

/// BFS first, SMT when `rule` fires or BFS gives up. With `pause` BFS waits while SMT
/// runs and resumes if SMT is inconclusive. Unknown only if both engines are.
pub fn plan<const N: usize, P: Proto<N>>(
    p: &P,
    depth: usize,
    e: Encoding,
    rule: Rule,
    pause: bool,
    limits: &Limits,
) -> Outcome {
    let start = Instant::now();
    let control = Arc::new(Control::default());
    std::thread::scope(|scope| {
        let (send, events) = mpsc::channel();
        let shared = control.clone();
        scope.spawn(move || {
            let mut fired = false;
            let v = probe::bfs(p, depth, limits.states, &shared, |seen| {
                if !fired && rule.fires(seen, depth) {
                    fired = true;
                    shared.pause(pause);
                    let _ = send.send(Event::Start);
                }
            });
            let _ = send.send(Event::Done(v, start.elapsed()));
        });
        let mut explicit = None;
        if let Event::Done(verdict, decided) = events.recv().expect("BFS panicked") {
            if conclusive(&verdict) {
                return Outcome {
                    verdict,
                    winner: "bfs",
                    decided,
                    smt_started: None,
                };
            }
            explicit = Some((verdict, decided));
        }
        let smt_started = Some(start.elapsed());
        let (gate, stop, done) = (
            Gate::default(),
            AtomicBool::new(false),
            AtomicBool::new(false),
        );
        let ctx = z3::Context::thread_local();
        let (b, s) = std::thread::scope(|inner| {
            let handle = ctx.handle();
            let (gate, stop, done) = (&gate, &stop, &done);
            // Stops SMT once BFS is conclusive.
            let watcher = inner.spawn(move || {
                let result = explicit.unwrap_or_else(|| match events.recv() {
                    Ok(Event::Done(v, at)) => (v, at),
                    _ => panic!("BFS panicked"),
                });
                if conclusive(&result.0) {
                    stop.store(true, Relaxed);
                    // Repeat: an interrupt that lands before a check starts is lost.
                    while !done.load(Relaxed) {
                        gate.interrupt(&handle);
                        std::thread::sleep(Duration::from_micros(200));
                    }
                }
                result
            });
            let finished = SetOnDrop(done);
            let (v, _) = smt(p, depth, e, limits.smt_ms, gate, &|| stop.load(Relaxed));
            let at = start.elapsed();
            drop(finished);
            if conclusive(&v) {
                control.cancel();
            } else {
                control.pause(false);
            }
            (watcher.join().expect("BFS panicked"), (v, at))
        });
        if conclusive(&b.0) && conclusive(&s.0) {
            let safe = |v: &Verdict| matches!(v, Verdict::Safe { .. });
            assert_eq!(safe(&b.0), safe(&s.0), "engines disagree");
        }
        let bfs_wins = conclusive(&b.0) && (!conclusive(&s.0) || b.1 <= s.1);
        let (winner, (verdict, decided)) = if bfs_wins { ("bfs", b) } else { ("smt", s) };
        let winner = if conclusive(&verdict) { winner } else { "none" };
        Outcome {
            verdict,
            winner,
            decided,
            smt_started,
        }
    })
}
