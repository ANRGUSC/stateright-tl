//! See Link.tla for the same four queries under the same completion convention.
use stateright::{temporal::*, Model};
use Action::*;
use Phase::*;

#[derive(Clone, Copy, Debug, Hash, Eq, PartialEq)]
enum Phase {
    Up,
    Down,
    Done,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Action {
    Toggle,
    Deliver,
    Submit,
}

struct Link;
impl Model for Link {
    type State = Phase;
    type Action = Action;
    fn init_states(&self) -> Vec<Phase> {
        vec![Up]
    }
    fn actions(&self, _: &Phase, out: &mut Vec<Action>) {
        out.extend([Toggle, Deliver, Submit]);
    }
    fn next_state(&self, s: &Phase, a: Action) -> Option<Phase> {
        match (s, a) {
            (Up, Toggle) => Some(Down),
            (Down, Toggle) | (Done, Submit) => Some(Up),
            (Up, Deliver) => Some(Done),
            _ => None,
        }
    }
}
fn main() {
    let g = Graph::explore(&Link, Mode::Tlc, Limits::default()).unwrap();
    assert_eq!((g.stats().states, g.stats().edges), (3, 7));
    let done = Formula::state("done", |s: &Phase| *s == Done);
    let response = (!done.clone()).leads_to(done);
    let delivered = Formula::step("delivered", |_, a, _| a == Some(&Deliver));
    let repeat = delivered.eventually().always();
    let mut fs = vec![
        Fairness::weak("toggle", |_, a, _| *a == Toggle),
        Fairness::weak("deliver", |_, a, _| *a == Deliver),
    ];
    let run = |label: &str,
               p: &Formula<Phase, Action>,
               fs: &[Fairness<Phase, Action>],
               expected: bool| {
        match g.check(p, fs) {
            Verdict::Verified if expected => println!("{label} holds"),
            Verdict::Violated(t) if !expected => {
                assert!(g.replay(&t) && g.fair(&t, fs));
                assert_eq!(g.holds(&t, p), Some(false));
                println!("{label} fails\n{}", g.display(&t).unwrap());
            }
            v => panic!("{label} unexpected result {v:?}"),
        }
    };
    run("Weak Response", &response, &fs, false);
    fs[1] = Fairness::strong("deliver", |_, a, _| *a == Deliver);
    run("Strong Response", &response, &fs, true);
    run("Strong Repeat", &repeat, &fs, false);
    fs.push(Fairness::weak("submit", |_, a, _| *a == Submit));
    run("Recurring Repeat", &repeat, &fs, true);
}
