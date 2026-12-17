//! One outstanding message on a flapping link. Also demonstrates stable leader
//! information on a pair of nodes under recurring announcements.
use serde::Serialize;
use stateright::{Model, temporal::*};
#[derive(Hash, Clone, Eq, PartialEq, Debug, Serialize)]
struct State {
    up: bool,
    in_flight: bool,
    effects: u8,
    acked: bool,
    knows_best: bool,
}
#[derive(Clone, Copy, Eq, PartialEq, Debug, Serialize)]
enum Event {
    Toggle,
    Retry,
    Drop,
    Receive,
    Ack,
    Announce,
}
struct Link;
impl Model for Link {
    type State = State;
    type Action = Event;
    fn init_states(&self) -> Vec<State> {
        vec![State {
            up: false,
            in_flight: false,
            effects: 0,
            acked: false,
            knows_best: false,
        }]
    }
    fn actions(&self, s: &State, out: &mut Vec<Event>) {
        use Event::*;
        out.push(Toggle);
        if s.up {
            out.push(Announce)
        }
        if !s.acked {
            if s.in_flight {
                out.push(Drop);
                if s.up {
                    out.push(Receive)
                }
            } else {
                out.push(Retry)
            }
            if s.effects == 1 && s.up {
                out.push(Ack)
            }
        }
    }
    fn next_state(&self, s: &State, a: Event) -> Option<State> {
        use Event::*;
        let mut t = s.clone();
        match a {
            Toggle => t.up = !t.up,
            Retry => t.in_flight = true,
            Drop => t.in_flight = false,
            Receive => {
                if t.effects == 0 {
                    t.effects += 1
                }
                t.in_flight = false
            }
            Ack => {
                t.acked = true;
                t.in_flight = false
            }
            Announce => t.knows_best = true,
        }
        Some(t)
    }
}
fn main() {
    use Event::*;
    let g = Graph::explore(&Link, Mode::Tlc, Limits::default()).unwrap();
    assert_eq!(
        g.invariant(|s| s.effects <= 1 && (!s.acked || s.effects == 1)),
        Verdict::Verified
    );
    // Toggle fairness alone cannot force the link to be up while a frame is in flight.
    // Require a retry on an up link if that opportunity recurs.
    let mut fair = vec![
        Fairness::weak("connectivity changes", |_, a, _| *a == Toggle),
        Fairness::strong("retry when up", |s: &State, a, _| s.up && *a == Retry),
        Fairness::strong("deliver", |_, a, _| *a == Receive),
        Fairness::strong("ack", |_, a, _| *a == Ack),
        Fairness::strong("leader announcement", |_, a, _| *a == Announce),
    ];
    let done = Formula::state("complete", |s: &State| s.acked).eventually();
    let stable = Formula::state("agree", |s: &State| s.knows_best)
        .always()
        .eventually();
    let both = done.clone().and(stable.clone());
    assert_eq!(g.check(&both, &fair), Verdict::Verified);
    std::fs::write(
        "target/wireless-graph.json",
        g.evidence(&both, &fair).unwrap().to_string(),
    )
    .unwrap();
    let Verdict::Violated(path) = g.check(&Formula::constant(false), &fair) else {
        panic!("missing fair run");
    };
    for (p, skip) in [(done, 2), (stable, 4)] {
        let mut data = g.evidence(&p, &fair).unwrap();
        data["fair_path"] = serde_json::to_value(&path).unwrap();
        std::fs::write(format!("target/goal-{skip}.json"), data.to_string()).unwrap();
        let removed = fair.remove(skip);
        let Verdict::Violated(t) = g.check(&p, &fair) else {
            panic!()
        };
        assert!(g.fair(&t, &fair) && g.replay(&t));
        println!("Without {}\n{}", removed.name, g.display(&t).unwrap());
        std::fs::write(
            format!("target/wireless-{skip}.json"),
            g.trace_json(&t).unwrap().to_string(),
        )
        .unwrap();
        fair.insert(skip, removed);
    }
    println!("{:?}", g.stats());
}
