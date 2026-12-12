//! Event adapter only. The four transition implementations live in the external checkout.
use protocol_api::{Action, Event, NodeId, Protocol};
use stateright::{temporal::*, Model};
use std::collections::BTreeSet;
const B: NodeId = NodeId::letter(b'B');
const C: NodeId = NodeId::letter(b'C');
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Kind {
    Coap,
    Commit,
    Election,
    Route,
}
#[derive(Clone, Debug, Eq, Hash, PartialEq, Ord, PartialOrd)]
enum Input {
    Start,
    Timer(u8),
    Frame(NodeId, Vec<u8>),
}
impl Input {
    fn event(&self) -> Event<'_> {
        match self {
            Self::Start => Event::Start,
            Self::Timer(k) => Event::Timer(*k),
            Self::Frame(from, bytes) => Event::Receive { from: *from, bytes },
        }
    }
}
type Job = (u64, NodeId, Input);
#[derive(Debug, Clone, Eq, PartialEq, Hash)]
struct State {
    votes: u8,
    remaining: u8,
    logs: Vec<Vec<(u64, Input)>>,
    pending: Vec<Job>,
    decisions: Vec<Option<bool>>,
    leaders: Vec<NodeId>,
    reported: Vec<Option<NodeId>>,
    routes: Vec<Vec<Option<NodeId>>>,
    effects: u8,
    acked: bool,
}
#[derive(Debug, Clone, Copy, Eq, PartialEq)]
enum Choice {
    Process(usize),
    Drop(usize),
}
#[derive(Clone)]
struct Radio {
    kind: Kind,
    nodes: Vec<NodeId>,
    budget: u8,
}
impl Radio {
    fn new(kind: Kind, budget: u8) -> Self {
        let nodes = match kind {
            Kind::Commit => vec![
                C,
                NodeId::letter(b'P'),
                NodeId::letter(b'Q'),
                NodeId::letter(b'R'),
            ],
            Kind::Coap => vec![NodeId::A, B],
            _ => vec![NodeId::A, B, C],
        };
        Self {
            kind,
            nodes,
            budget,
        }
    }
    fn dispatch(&self, s: &mut State, (now, id, event): Job) {
        let i = self.nodes.iter().position(|x| *x == id).unwrap();
        let history = &mut s.logs[i];
        // No Clone, Eq or inspection of private fields is required. Reconstruct the
        // exact local state by deterministic replay, collecting only the new effects.
        let mut reports = vec![];
        let mut run = |node: &mut dyn Protocol| {
            for (at, input) in history.iter() {
                node.on_timed_event(*at, input.event(), &mut |_| {})
            }
            node.on_timed_event(now, event.event(), &mut |a| match a {
                Action::SetTimer { id: k, after_ms } => {
                    s.pending.push((now + after_ms as u64, id, Input::Timer(k)))
                }
                Action::Broadcast(bytes) => {
                    for &to in &self.nodes {
                        if id.index().abs_diff(to.index()) == 1 {
                            s.pending
                                .push((now + 1, to, Input::Frame(id, bytes.to_vec())))
                        }
                    }
                }
                Action::Unicast { to, bytes } => {
                    if self.kind != Kind::Commit {
                        assert_eq!(id.index().abs_diff(to.index()), 1)
                    }
                    s.pending
                        .push((now + 1, to, Input::Frame(id, bytes.to_vec())))
                }
                Action::Report(msg) => reports.push(msg.to_string()),
            });
        };
        match self.kind {
            Kind::Commit => {
                let mut p = two_phase_commit::TwoPhaseCommit::new(
                    id,
                    i == 0 || s.votes & (1 << (i - 1)) != 0,
                );
                run(&mut p);
                s.decisions[i] = p.decision()
            }
            Kind::Election => {
                let mut p = leader_election::Election::new(id, i as u32);
                run(&mut p);
                s.leaders[i] = p.leader().0;
                if reports.iter().any(|x| x.starts_with("leader=")) {
                    s.reported[i] = Some(p.leader().0)
                }
            }
            Kind::Route => {
                let mut p = aodv::Aodv::new(id, C);
                run(&mut p);
                s.routes[i] = self
                    .nodes
                    .iter()
                    .map(|&d| p.route(d).map(|r| r.next))
                    .collect();
            }
            Kind::Coap => {
                let mut p = coap_confirmable::Demo::for_demo(id);
                run(&mut p);
                for text in reports {
                    if text.starts_with("exchange 7 effect=") {
                        assert_eq!(id, B);
                        s.effects += 1
                    }
                    if text.starts_with("exchange 7 complete,") {
                        assert_eq!(id, NodeId::A);
                        s.acked = true
                    }
                }
            }
        }
        history.push((now, event));
        s.pending.sort();
    }
}
impl Model for Radio {
    type State = State;
    type Action = Choice;
    fn properties(&self) -> Vec<stateright::Property<Self>> {
        vec![stateright::Property::<Self>::always("agreement", |_, s| {
            s.decisions.iter().flatten().all(|d| *d == (s.votes == 7))
        })]
    }
    fn init_states(&self) -> Vec<State> {
        let n = self.nodes.len();
        (0..if self.kind == Kind::Commit { 8 } else { 1 })
            .map(|votes| {
                let mut s = State {
                    votes,
                    remaining: self.budget,
                    logs: vec![vec![]; n],
                    pending: vec![],
                    decisions: vec![None; n],
                    leaders: self.nodes.clone(),
                    reported: vec![None; n],
                    routes: vec![vec![None; n]; n],
                    effects: 0,
                    acked: false,
                };
                for &id in &self.nodes {
                    self.dispatch(&mut s, (0, id, Input::Start))
                }
                s
            })
            .collect()
    }
    fn actions(&self, s: &State, a: &mut Vec<Choice>) {
        for (i, (at, _, e)) in s.pending.iter().enumerate() {
            if *at != s.pending[0].0 {
                break;
            }
            a.push(Choice::Process(i));
            if s.remaining > 0 && matches!(e, Input::Frame(..)) {
                a.push(Choice::Drop(i))
            }
        }
    }
    fn next_state(&self, s: &State, a: Choice) -> Option<State> {
        let mut t = s.clone();
        match a {
            Choice::Process(i) => {
                let j = t.pending.remove(i);
                self.dispatch(&mut t, j)
            }
            Choice::Drop(i) => {
                t.pending.remove(i);
                t.remaining -= 1
            }
        }
        Some(t)
    }
}
fn loop_free(s: &State) -> bool {
    for d in 0..3 {
        for origin in 0..3 {
            let mut visited = BTreeSet::new();
            let mut v = origin;
            while v != d {
                if !visited.insert(v) {
                    return false;
                }
                let Some(next) = s.routes[v][d] else { break };
                v = next.index();
            }
        }
    }
    true
}
fn progress(k: Kind, s: &State) -> bool {
    match k {
        Kind::Coap => s.acked && s.effects == 1,
        Kind::Commit => s.decisions.iter().all(Option::is_some),
        Kind::Election => s.reported.iter().all(|r| *r == Some(C)),
        Kind::Route => s.routes[0][2] == Some(B) && s.routes[1][2] == Some(C),
    }
}

fn mutation() {
    use stateright::Checker;
    let model = Radio::new(Kind::Commit, 0);
    model
        .clone()
        .checker()
        .threads(1)
        .spawn_bfs()
        .join()
        .assert_properties();
    let mut cases = Vec::new();
    for mode in [Mode::Terminal, Mode::Tlc] {
        let g = Graph::explore(&model, mode, Limits::default()).unwrap();
        let fs = if mode == Mode::Tlc {
            vec![Fairness::weak("service", |_, _, _| true)]
        } else {
            vec![]
        };
        let f = Formula::state("decided", |s| progress(Kind::Commit, s))
            .always()
            .eventually();
        let Verdict::Violated(t) = g.check(&f, &fs) else {
            panic!()
        };
        assert!(g.replay(&t) && g.fair(&t, &fs));
        // Restrict the exported comparison to the unanimous yes initial, retaining
        // exactly the reachable subgraph for that vote vector.
        let mut edges = vec![];
        let mut safe = vec![];
        let mut done = vec![];
        for (i, s) in g.states().iter().enumerate() {
            if s.votes != 7 {
                continue;
            }
            if s.decisions.iter().flatten().all(|d| *d) {
                safe.push(i)
            }
            if progress(Kind::Commit, s) {
                done.push(i)
            }
            for e in g.edges(i) {
                if e.action.is_some() {
                    edges.push((i, 1, e.to))
                }
            }
        }
        let init: Vec<_> = g
            .initial()
            .iter()
            .copied()
            .filter(|&i| g.states()[i].votes == 7)
            .collect();
        if mode == Mode::Terminal {
            cases.push(serde_json::json!({"init":init,"edges":edges,"op":"G","p":safe}))
        }
        cases.push(serde_json::json!({"init":init,"edges":edges,"op":"FG","p":done,"terminal":mode==Mode::Terminal,"fair":if fs.is_empty(){vec![]}else{vec![(false,1)]}}));
        println!("production omission {mode:?} safety holds, progress violated");
    }
    std::fs::write("mutation.json", serde_json::to_string(&cases).unwrap()).unwrap();
}
fn main() {
    if std::env::args().any(|s| s == "--mutate") {
        return mutation();
    }

    for k in [Kind::Coap, Kind::Commit, Kind::Election, Kind::Route] {
        for budget in if k == Kind::Coap {
            vec![0, 1, 10]
        } else {
            vec![0, 1]
        } {
            let model = Radio::new(k, budget);
            let g = Graph::explore(
                &model,
                Mode::Tlc,
                Limits {
                    states: Some(100000),
                    ..Default::default()
                },
            )
            .unwrap();
            assert_eq!(
                g.invariant(|s| match k {
                    Kind::Coap => s.effects <= 1 && (!s.acked || s.effects == 1),
                    Kind::Commit => s.decisions.iter().flatten().all(|d| *d == (s.votes == 7)),
                    Kind::Election =>
                        s.leaders
                            .iter()
                            .enumerate()
                            .all(|(i, l)| l.index() >= i && l.index() < 3)
                            && (budget > 0 || s.reported.iter().flatten().all(|l| *l == C)),
                    Kind::Route => loop_free(s),
                }),
                Verdict::Verified
            );
            assert_eq!(
                g.step_invariant(|s, _, t| s
                    .decisions
                    .iter()
                    .zip(&t.decisions)
                    .all(|(x, y)| x.is_none() || x == y)
                    && s.leaders.iter().zip(&t.leaders).all(|(x, y)| x <= y)),
                Verdict::Verified
            );
            let fs = [Fairness::weak("serve pending events", |_, _, _| true)];
            let f = Formula::state("complete", move |s| progress(k, s))
                .always()
                .eventually();
            let verdict = g.check(&f, &fs);
            let expected = budget == 0 || (k == Kind::Coap && budget == 1);
            let outcome = match verdict {
                Verdict::Verified if expected => "holds",
                Verdict::Violated(t) if !expected => {
                    assert!(g.replay(&t) && g.fair(&t, &fs));
                    std::fs::write(
                        format!("{k:?}-{budget}.json"),
                        g.trace_json(&t).unwrap().to_string(),
                    )
                    .unwrap();
                    "violated"
                }
                v => panic!("{k:?} {budget} unexpected outcome {v:?}"),
            };
            if budget == 0 {
                assert!(matches!(g.check(&f, &[]), Verdict::Violated(_)))
            }
            println!(
                "{k:?},{budget},{},{},pass,{outcome}",
                g.stats().states,
                g.stats().edges
            );
        }
    }
}
