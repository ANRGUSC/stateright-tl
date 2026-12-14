//! See Link.tla for the same four queries under the same completion convention.
#[cfg(not(stack))]
use stateright::temporal::*;
use stateright::Model;
#[cfg(stack)]
use stateright::{Checker, Fairness, Property};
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
    #[cfg(stack)]
    Stutter,
}

#[cfg(not(stack))]
struct Link;
#[cfg(stack)]
struct Link {
    strong: bool,
    submit: bool,
    query: u8,
}
impl Model for Link {
    type State = Phase;
    type Action = Action;
    fn init_states(&self) -> Vec<Phase> {
        vec![Up]
    }
    fn actions(&self, _: &Phase, out: &mut Vec<Action>) {
        out.extend([Toggle, Deliver, Submit]);
        #[cfg(stack)]
        out.push(Stutter);
    }
    fn next_state(&self, s: &Phase, a: Action) -> Option<Phase> {
        match (s, a) {
            (Up, Toggle) => Some(Down),
            (Down, Toggle) | (Done, Submit) => Some(Up),
            (Up, Deliver) => Some(Done),
            #[cfg(stack)]
            (_, Stutter) => Some(*s),
            _ => None,
        }
    }
    #[cfg(stack)]
    fn fairness(&self) -> Vec<Fairness<Self>> {
        let mut fs = vec![Fairness::weak(|_, a| *a == Toggle)];
        fs.push(if self.strong {
            Fairness::strong(|_, a| *a == Deliver)
        } else {
            Fairness::weak(|_, a| *a == Deliver)
        });
        if self.submit {
            fs.push(Fairness::weak(|_, a| *a == Submit));
        }
        fs
    }
    #[cfg(stack)]
    fn properties(&self) -> Vec<Property<Self>> {
        vec![match self.query {
            0 => Property::leads_to("goal", |_, s| *s != Done, |_, s| *s == Done),
            1 => Property::leads_to("goal", |_, _| true, |_, s| *s == Done),
            2 => Property::leads_to("goal", |_, _| true, |_, s| *s != Done),
            _ => unreachable!(),
        }]
    }
}
#[cfg(stack)]
fn main() {
    for bfs in [true, false] {
        let check = |strong, submit, query| {
            let b = Link {
                strong,
                submit,
                query,
            }
            .checker()
            .threads(1);
            if bfs {
                b.spawn_bfs().join().discovery("goal").is_none()
            } else {
                b.spawn_dfs().join().discovery("goal").is_none()
            }
        };
        // Only Deliver enters Done from outside. Infinitely many entries
        // amount to infinitely many visits on both sides of that boundary.
        let repeat = |submit| check(true, submit, 1) & check(true, submit, 2);
        let answers = [
            check(false, false, 0),
            check(true, false, 0),
            repeat(false),
            repeat(true),
        ];
        assert_eq!(answers, [false, true, false, true]);
        println!("PR 94 {} {answers:?}", if bfs { "BFS" } else { "DFS" });
    }
}
#[cfg(not(stack))]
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
