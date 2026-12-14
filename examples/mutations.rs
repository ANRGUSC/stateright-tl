//! Emit baseline and mutated control models for validation/mutations.py.
use serde_json::json;
use stateright::{temporal::*, Checker, Model, Property};
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Fault {
    Clean,
    MissingRetry,
    BadTimer,
    NoAck,
    Ignore,
    EarlyAck,
    InfiniteRetry,
    Starvation,
    Stop,
    WrongAddress,
    Duplicate,
    ForgetParticipant,
    UnstableLeader,
}
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
enum Phase {
    Queued,
    Sent,
    Waiting,
    Timer,
    Complete,
    Stopped,
    FirstNotice,
    SecondNotice,
    Running,
    Elected,
}
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
struct State {
    phase: Phase,
    lost: bool,
    effects: u8,
    wrong: bool,
}
#[derive(Debug, Clone, Copy, Eq, PartialEq)]
enum Action {
    Send,
    Receive,
    Loss,
    Ack,
    Fire,
    Skip,
    Notify,
    Elect,
    Reset,
}
#[derive(Clone)]
struct Protocol {
    fault: Fault,
    initial: Phase,
}
impl State {
    fn safe(&self) -> bool {
        self.effects <= 1 && !self.wrong && (self.phase != Phase::Complete || self.effects == 1)
    }
    fn done(&self) -> bool {
        matches!(
            self.phase,
            Phase::Complete | Phase::Elected | Phase::SecondNotice
        )
    }
}
impl Model for Protocol {
    type State = State;
    type Action = Action;
    fn init_states(&self) -> Vec<State> {
        vec![State {
            phase: self.initial,
            lost: false,
            effects: 0,
            wrong: false,
        }]
    }
    fn properties(&self) -> Vec<Property<Self>> {
        vec![Property::<Self>::always("safe", |_, s| s.safe())]
    }
    fn actions(&self, s: &State, a: &mut Vec<Action>) {
        use {Action::*, Fault::*, Phase::*};
        match s.phase {
            Queued => a.push(Send),
            Sent => {
                a.push(Receive);
                if !s.lost {
                    a.push(Loss)
                }
            }
            Waiting => {
                if self.fault != NoAck {
                    a.push(Ack)
                }
                if !s.lost {
                    a.push(Loss)
                }
            }
            Timer if self.fault != MissingRetry => a.push(Fire),
            Running => a.push(Elect),
            Elected if self.fault == UnstableLeader => a.push(Reset),
            FirstNotice if self.fault != ForgetParticipant => a.push(Notify),
            _ => (),
        }
        if self.fault == Starvation && s.phase == Sent {
            a.push(Skip)
        }
    }
    fn next_state(&self, s: &State, a: Action) -> Option<State> {
        use {Action::*, Fault::*, Phase::*};
        let mut t = *s;
        t.phase = match (a, self.fault) {
            (Send, Stop) => Stopped,
            (Send, WrongAddress) => {
                t.wrong = true;
                Sent
            }
            (Send, EarlyAck) => Complete,
            (Send, _) => Sent,
            (Receive, Ignore) => Sent,
            (Receive, InfiniteRetry) => Timer,
            (Receive, f) => {
                t.effects = if f == Duplicate { s.effects + 1 } else { 1 };
                Waiting
            }
            (Loss, _) => {
                t.lost = true;
                Timer
            }
            (Fire, BadTimer) => Timer,
            (Fire, _) => Queued,
            (Ack, _) => Complete,
            (Skip, _) => s.phase,
            (Notify, _) => SecondNotice,
            (Elect, _) => Elected,
            (Reset, _) => Running,
        };
        Some(t)
    }
}
fn fails(g: &Graph<Protocol>, v: Verdict) -> bool {
    match v {
        Verdict::Verified => false,
        Verdict::Violated(t) => {
            assert!(g.replay(&t));
            true
        }
        v => panic!("{v:?}"),
    }
}
fn main() {
    use {Fault::*, Phase::*};
    for (group, start, faults) in [
        (
            "delivery",
            Queued,
            vec![
                Clean,
                MissingRetry,
                BadTimer,
                NoAck,
                Ignore,
                EarlyAck,
                InfiniteRetry,
                Starvation,
                Stop,
                WrongAddress,
                Duplicate,
            ],
        ),
        ("decision", FirstNotice, vec![Clean, ForgetParticipant]),
        ("election", Running, vec![Clean, UnstableLeader]),
    ] {
        for fault in faults {
            let m = Protocol {
                fault,
                initial: start,
            };
            let safety = m
                .clone()
                .checker()
                .threads(1)
                .spawn_bfs()
                .join()
                .discovery("safe")
                .is_some();
            let mut results = vec![];
            for mode in [Mode::Terminal, Mode::Tlc] {
                let g = Graph::explore(&m, mode, Limits::default()).unwrap();
                let f = Formula::state("done", State::done).always().eventually();
                let fs = if mode == Mode::Tlc {
                    vec![Fairness::weak("service", |_, a, _| *a != Action::Skip)]
                } else {
                    vec![]
                };
                let failed = fails(&g, g.check(&f, &fs));
                let mut edges = vec![];
                for i in 0..g.states().len() {
                    for e in g.edges(i) {
                        if let Some(a) = e.action {
                            edges.push((i, usize::from(a != Action::Skip), e.to))
                        }
                    }
                }
                let ids = |p: fn(&State) -> bool| {
                    g.states()
                        .iter()
                        .enumerate()
                        .filter_map(|(i, s)| p(s).then_some(i))
                        .collect::<Vec<_>>()
                };
                let name = format!("{group}-{fault:?}");
                if mode == Mode::Terminal {
                    assert_eq!(safety, fails(&g, g.invariant(State::safe)));
                    results.push(json!({"name":name,"init":g.initial(),"edges":edges,"p":ids(State::safe),"op":"G","detected":safety}));
                }
                results.push(json!({"name":name,"init":g.initial(),"edges":edges,"p":ids(State::done),"op":"FG","terminal":mode==Mode::Terminal,"fair":if mode==Mode::Terminal{vec![]}else{vec![(false,1)]},"detected":failed}));
            }
            println!("{}", json!(results));
        }
    }
}
