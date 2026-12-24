//! One model, one property and one set of fairness assumptions, checked by the Rust engine, by Lasso, or by both.
//!
//!     cargo run --features temporal-lasso --example backends -- --backend both
//!     cargo run --features temporal-lasso --example backends -- --backend lasso --fairness strong --json
//!
//! A sender alternates between idle and backoff. Only while idle can it deliver, so delivery is enabled again
//! and again but never continuously. Weak fairness then permits a run that never delivers. Strong fairness
//! does not.
//!
//! The exit code is 0 if the property is verified, 1 if it is violated and 2 without a conclusion. Lasso and
//! both need the worker, see docs/temporal/lasso.md.
use stateright::{Model, temporal::*};

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
enum State {
    Idle,
    Backoff,
    Delivered,
}
#[derive(Clone, Copy, Debug, PartialEq)]
enum Step {
    Wait,
    Retry,
    Deliver,
}
struct Sender;
impl Model for Sender {
    type State = State;
    type Action = Step;
    fn init_states(&self) -> Vec<State> {
        vec![State::Idle]
    }
    fn actions(&self, s: &State, out: &mut Vec<Step>) {
        match s {
            State::Idle => out.extend([Step::Wait, Step::Deliver]),
            State::Backoff => out.push(Step::Retry),
            State::Delivered => (),
        }
    }
    fn next_state(&self, _: &State, a: Step) -> Option<State> {
        Some(match a {
            Step::Wait => State::Backoff,
            Step::Retry => State::Idle,
            Step::Deliver => State::Delivered,
        })
    }
}

/// Every step the sender can take continuously is taken eventually. Delivery has the given strength.
fn assumptions(strong: bool) -> [Fairness<State, Step>; 2] {
    let deliver = |_: &State, a: &Step, _: &State| *a == Step::Deliver;
    [
        Fairness::weak("clock", |_, _, _| true),
        if strong {
            Fairness::strong("delivery", deliver)
        } else {
            Fairness::weak("delivery", deliver)
        },
    ]
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut args = pico_args::Arguments::from_env();
    let backend: Backend = args.opt_value_from_str("--backend")?.unwrap_or_default();
    let fairness: String = args
        .opt_value_from_str("--fairness")?
        .unwrap_or_else(|| "weak".into());
    let json = args.contains("--json");
    let rest = args.finish();
    if !rest.is_empty() || !["weak", "strong"].contains(&&*fairness) {
        return Err("usage: [--backend rust|lasso|both] [--fairness weak|strong] [--json]".into());
    }

    let graph = Graph::explore(&Sender, Mode::Tlc, Limits::default())
        .map_err(|r| format!("exploration stopped: {r:?}"))?;
    let fair = assumptions(fairness == "strong");
    let property = Formula::state("delivered", |s| *s == State::Delivered).eventually();

    // For a single query with default options, graph.check_with_backend(&property, &fair, backend) does the same.
    let report = graph
        .assuming(&fair)
        .with_backend(backend, LassoOptions::default())
        .replaying()
        .check(&property);

    let trace = report.trace();
    if json {
        let shown = trace.and_then(|t| graph.trace_json(t));
        let out = serde_json::json!({"property": "F delivered", "fairness": fairness, "report": report, "trace": shown});
        println!("{}", serde_json::to_string_pretty(&out)?);
    } else {
        println!("F delivered under {fairness} fairness: {report}");
        if let Some(t) = trace {
            assert!(graph.replay(t));
            println!("{}", graph.display(t).unwrap());
        }
    }
    std::process::exit(match report.verdict {
        Verdict::Verified => 0,
        Verdict::Violated(_) => 1,
        _ => 2,
    })
}
