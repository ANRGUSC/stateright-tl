//! Two replicas. The primary stays alive. Its backup promotes itself on timeout
//! and steps down on a heartbeat. Examine both a healthy link and partitions.
use stateright::{Model, temporal::*};

#[cfg(feature = "temporal-lasso")]
#[path = "../integration/lasso-worker/suite.rs"]
mod suite;

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
struct State {
    up: bool,
    missed: u8,
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum Tick {
    Heartbeat,
    Gap,
    Partition,
}

struct Pair {
    partitions: bool,
}

impl Model for Pair {
    type State = State;
    type Action = Tick;
    fn init_states(&self) -> Vec<State> {
        vec![State {
            up: true,
            missed: 0,
        }]
    }
    fn actions(&self, s: &State, out: &mut Vec<Tick>) {
        out.push(Tick::Heartbeat);
        // At most one consecutive empty slot while connected. Reconnection
        // may start with one empty slot, even after a long outage.
        if !s.up || s.missed == 0 {
            out.push(Tick::Gap);
        }
        if self.partitions {
            out.push(Tick::Partition);
        }
    }
    fn next_state(&self, s: &State, a: Tick) -> Option<State> {
        Some(State {
            up: !matches!(a, Tick::Partition),
            missed: if matches!(a, Tick::Heartbeat) {
                0
            } else {
                (s.missed + 1).min(2)
            },
        })
    }
}

fn experiment() {
    for partitions in [false, true] {
        let pair = Pair { partitions };
        let graph = Graph::explore(&pair, Mode::Tlc, Limits::default()).unwrap();
        let fair = [Fairness::weak("clock", |_, _, _| true)];
        let connected = Formula::state("up", |s: &State| s.up).always().eventually();
        for timeout in [1, 2] {
            // The leader choice is derived, so changing the timeout reuses the graph.
            let agree = Formula::state("agree", move |s: &State| s.missed < timeout);
            let recurring = agree.clone().eventually().always();
            let stable = agree.always().eventually();
            let guard = |goal| {
                if partitions {
                    connected.clone().implies(goal)
                } else {
                    goal
                }
            };
            assert_eq!(
                graph.check(&guard(recurring.clone()), &fair),
                Verdict::Verified
            );
            if partitions {
                // Permanent isolation is a real counterexample without the premise.
                assert!(matches!(
                    graph.check(&recurring, &fair),
                    Verdict::Violated(_)
                ));
            }
            let property = guard(stable);
            let verdict = graph.check(&property, &fair);
            println!(
                "partitions={partitions} timeout={timeout} recurrence=true stabilization={}",
                verdict == Verdict::Verified
            );
            if timeout == 1 {
                let Verdict::Violated(t) = verdict else {
                    panic!("expected repeated promotion")
                };
                assert!(graph.replay(&t) && graph.fair(&t, &fair));
                assert_eq!(graph.holds(&t, &connected), Some(true));
                assert_eq!(graph.holds(&t, &recurring), Some(true));
                assert_eq!(graph.holds(&t, &property), Some(false));
                println!("{}", graph.display(&t).unwrap());
            } else {
                assert_eq!(verdict, Verdict::Verified);
            }
        }
    }
}
/// Input for integration/lasso-worker/compare.py
#[cfg(feature = "temporal-lasso")]
fn compare() {
    for partitions in [false, true] {
        let pair = Pair { partitions };
        let start = std::time::Instant::now();
        let graph = Graph::explore(&pair, Mode::Tlc, Limits::default()).unwrap();
        let explore = start.elapsed();
        let groups = suite::standard(
            |s: &State| s.up,
            |s| s.missed == 0,
            |_, a| matches!(a, Tick::Heartbeat),
        );
        let name = format!("heartbeat{}", partitions as u8);
        suite::run(&name, &graph, explore, &groups);
    }
}

fn main() {
    #[cfg(feature = "temporal-lasso")]
    if std::env::args().nth(1).as_deref() == Some("compare") {
        return compare();
    }
    experiment();
}

#[test]
fn election_after_reconnection() {
    experiment();
}
