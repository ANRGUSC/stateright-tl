//! Two participants, fixed votes, one coordinator. Two phases with arbitrary
//! delivery order. A lost decision has no retransmission in this model.
use serde::Serialize;
use serde_json::json;
use stateright::{temporal::*, Checker, Model, Property};

#[derive(Clone, Copy, Debug, Hash, Eq, PartialEq, Serialize)]
struct State {
    votes: u8,
    received: u8,
    notified: u8,
    lost: u8,
    commits: u8,
    recorded: u8,
}
impl State {
    fn safe(&self) -> bool {
        self.recorded == self.votes & self.received
            && self.commits == if self.votes == 3 { self.notified } else { 0 }
    }
    fn done(&self) -> bool {
        self.notified == 3
    }
}
#[derive(Clone, Copy, Debug, Serialize, Eq, PartialEq)]
enum Message {
    Vote(u8),
    Decision(u8),
    Lose(u8),
}
#[derive(Clone, Copy, Debug)]
enum Fault {
    Suppress,
    Spin,
    Flip,
}
#[derive(Clone, Default)]
struct Commit {
    loss: bool,
    mutation: Option<(State, Message, Fault)>,
}
impl Model for Commit {
    type State = State;
    type Action = Message;
    fn properties(&self) -> Vec<Property<Self>> {
        vec![Property::<Self>::always(
            "agreement and valid messages",
            |_, s| s.safe(),
        )]
    }
    fn init_states(&self) -> Vec<State> {
        (0..4)
            .map(|votes| State {
                votes,
                received: 0,
                notified: 0,
                lost: 0,
                commits: 0,
                recorded: 0,
            })
            .collect()
    }
    fn actions(&self, s: &State, out: &mut Vec<Message>) {
        for bit in [1, 2] {
            if s.received != 3 {
                if s.received & bit == 0 {
                    out.push(Message::Vote(bit));
                }
            } else if (s.notified | s.lost) & bit == 0 {
                out.push(Message::Decision(bit));
                if self.loss && s.lost == 0 {
                    out.push(Message::Lose(bit));
                }
            }
        }
    }
    fn next_state(&self, s: &State, a: Message) -> Option<State> {
        let fault = self
            .mutation
            .filter(|(x, m, _)| x == s && *m == a)
            .map(|(_, _, f)| f);
        let flip = match fault {
            Some(Fault::Suppress) => return None,
            Some(Fault::Spin) => return Some(*s),
            Some(Fault::Flip) => true,
            None => false,
        };
        let mut t = *s;
        match a {
            Message::Vote(b) => {
                t.received |= b;
                if (s.votes & b != 0) ^ flip {
                    t.recorded |= b;
                }
            }
            Message::Decision(b) => {
                t.notified |= b;
                if (s.recorded == 3) ^ flip {
                    t.commits |= b;
                }
            }
            Message::Lose(b) => t.lost |= b,
        }
        Some(t)
    }
}
fn service() -> Fairness<State, Message> {
    Fairness::weak("process network event", |_, _, _| true)
}
fn failed(g: &Graph<Commit>, v: Verdict) -> bool {
    match v {
        Verdict::Verified => false,
        Verdict::Violated(t) => {
            assert!(g.replay(&t));
            true
        }
        other => panic!("{other:?}"),
    }
}
fn cases(model: &Commit, name: &str) {
    let safety = model
        .clone()
        .checker()
        .threads(1)
        .spawn_bfs()
        .join()
        .discovery("agreement and valid messages")
        .is_some();
    let mut cases = vec![];
    for mode in [Mode::Terminal, Mode::Tlc] {
        let g = Graph::explore(model, mode, Limits::default()).unwrap();
        let mut edges = vec![];
        for i in 0..g.states().len() {
            for e in g.edges(i) {
                if e.action.is_some() {
                    edges.push((i, 1, e.to));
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
        if mode == Mode::Terminal {
            assert_eq!(safety, failed(&g, g.invariant(State::safe)));
            cases.push(json!({"name":name,"edges":edges,"init":g.initial(),"p":ids(State::safe),"op":"G","detected":safety}));
        }
        let fair = mode == Mode::Tlc;
        let fs = if fair { vec![service()] } else { vec![] };
        let violation = failed(
            &g,
            g.check(
                &Formula::state("done", State::done).always().eventually(),
                &fs,
            ),
        );
        cases.push(json!({"name":name,"edges":edges,"init":g.initial(),"p":ids(State::done),"op":"FG","terminal":!fair,"fair":if fair{vec![(false,1)]}else{vec![]},"detected":violation}));
    }
    println!("{}", json!(cases));
}
fn certificates() {
    let mut runs = vec![];
    for loss in [false, true] {
        let model = Commit {
            loss,
            mutation: None,
        };
        let g = Graph::explore(&model, Mode::Terminal, Limits::default()).unwrap();
        assert_eq!(g.invariant(State::safe), Verdict::Verified);
        let fair = Graph::explore(&model, Mode::Tlc, Limits::default()).unwrap();
        let v = fair.fair_eventually(State::done, &[service()]);
        assert_eq!(failed(&fair, v), loss);
        let (rank, trace) = match g.ranking(State::done) {
            Ok(r) => {
                assert!(!loss);
                (Some(r), None)
            }
            Err(Verdict::Violated(t)) => {
                assert!(loss && g.replay(&t) && g.fair(&t, &[service()]));
                (None, Some(t))
            }
            Err(v) => panic!("{v:?}"),
        };
        let graph = g
            .evidence(
                &Formula::state("decided", State::done).eventually(),
                &[service()],
            )
            .unwrap();
        runs.push(json!({"loss":loss,"graph":graph,"rank":rank,"trace":trace}));
    }
    println!("{}", json!({"schema":"stateright.commit/1","runs":runs}));
}

fn main() {
    if std::env::args().nth(1).as_deref() == Some("--product") {
        let model = Commit::default();
        let g = Graph::explore(&model, Mode::Tlc, Limits::default()).unwrap();
        let p = Formula::state("done", State::done).always().eventually();
        let (v, snapshot) = g.product_evidence(&p, &[service()]).unwrap();
        assert_eq!(v, Verdict::Verified);
        println!("{snapshot}");
        return;
    }
    if std::env::args().nth(1).as_deref() == Some("--evidence") {
        return certificates();
    }
    let base = Commit::default();
    cases(&base, "commit-Clean");
    let g = Graph::explore(&base, Mode::Terminal, Limits::default()).unwrap();
    for (i, s) in g.states().iter().enumerate() {
        for (k, e) in g.edges(i).iter().enumerate() {
            if let Some(a) = e.action {
                for f in [Fault::Suppress, Fault::Spin, Fault::Flip] {
                    cases(
                        &Commit {
                            loss: false,
                            mutation: Some((*s, a, f)),
                        },
                        &format!("commit-{i}-{k}-{f:?}"),
                    );
                }
            }
        }
    }
}
