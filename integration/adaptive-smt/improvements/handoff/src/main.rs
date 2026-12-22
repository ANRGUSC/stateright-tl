//! Depth-free versions of the existing models, plain Stateright BFS on them, and a
//! layered BFS that closes every state within k steps and prints the frontier.
use stateright::{Checker, Model, Property};
use std::collections::HashSet;
use std::io::Write;

#[allow(dead_code)]
mod engine {
    include!(concat!(env!("OUT_DIR"), "/engine.rs"));
    /// The included State type is private to this module, so export it wrapped.
    #[derive(Clone, Debug, Hash, PartialEq, Eq)]
    pub struct Bare(State);
    pub struct Small(Case);
    impl super::Steps for Small {
        type S = Bare;
        fn new(name: &str, n: u32, mutant: bool) -> Self {
            let kind = match name {
                "allocation" => Kind::Allocation,
                "queue" => Kind::Queue,
                _ => panic!("unknown model"),
            };
            assert!((1..=16).contains(&n));
            Self(Case {
                kind,
                n,
                depth: 1, // lets next_state take one step from d = 0
                mutant,
                monitor: vec![],
            })
        }
        fn init(&self) -> Bare {
            Bare(self.0.init_states().remove(0))
        }
        fn size(&self, s: &Bare) -> u32 {
            self.0.edges(s.0.phase).len() as u32 * self.0.choices()
        }
        fn step(&self, s: &Bare, a: u32) -> Bare {
            Bare(State {
                d: 0,
                ..self.0.next_state(&s.0, a).unwrap()
            })
        }
        fn bad(&self, s: &Bare) -> bool {
            self.0.bad(s.0.phase, s.0.data) != 0
        }
        fn fields(&self, s: &Bare) -> Vec<u64> {
            [s.0.phase, s.0.data[0], s.0.data[1], s.0.data[2]]
                .map(u64::from)
                .into()
        }
    }
}
#[allow(dead_code)]
mod extracted {
    include!("../../../extraction/native.rs");
    /// The included State type is private to this module, so export it wrapped.
    #[derive(Clone, Debug, Hash, PartialEq, Eq)]
    pub struct Bare(State);
    pub struct Slice(Case);
    impl super::Steps for Slice {
        type S = Bare;
        fn new(name: &str, size: u32, mutant: bool) -> Self {
            assert!(matches!(name, "raft" | "reno"));
            Self(Case {
                raft: name == "raft",
                size,
                depth: 1,
                mutant,
            })
        }
        fn init(&self) -> Bare {
            Bare(self.0.init_states().remove(0))
        }
        fn size(&self, _: &Bare) -> u32 {
            self.0.size
        }
        fn step(&self, s: &Bare, a: u32) -> Bare {
            Bare(State {
                depth: 0,
                ..self.0.next_state(&s.0, a).unwrap()
            })
        }
        fn bad(&self, s: &Bare) -> bool {
            s.0.bad
        }
        fn fields(&self, s: &Bare) -> Vec<u64> {
            match &s.0.inner {
                Component::Raft(p) => vec![p.matched, p.next_idx, p.paused as u64],
                Component::Tcp(p) => vec![
                    p.cwnd as u64,
                    p.mss as u64,
                    p.ssthresh as u64,
                    p.rwnd as u64,
                    p.in_fast_recovery as u64,
                    p.in_rto_recovery as u64,
                ],
            }
        }
    }
}

trait Steps: Sized {
    type S: Clone + Eq + std::hash::Hash + std::fmt::Debug;
    fn new(name: &str, n: u32, mutant: bool) -> Self;
    fn init(&self) -> Self::S;
    fn size(&self, s: &Self::S) -> u32;
    fn step(&self, s: &Self::S, a: u32) -> Self::S;
    fn bad(&self, s: &Self::S) -> bool;
    fn fields(&self, s: &Self::S) -> Vec<u64>;
}

/// Stateright's own checker on the depth-free model.
struct Free<M>(M);
impl<M: Steps> Model for Free<M> {
    type State = M::S;
    type Action = u32;
    fn init_states(&self) -> Vec<M::S> {
        vec![self.0.init()]
    }
    fn actions(&self, s: &M::S, out: &mut Vec<u32>) {
        out.extend(0..self.0.size(s))
    }
    fn next_state(&self, s: &M::S, a: u32) -> Option<M::S> {
        Some(self.0.step(s, a))
    }
    fn properties(&self) -> Vec<Property<Self>> {
        vec![Property::<Self>::always("safe", |m, s| !m.0.bad(s))]
    }
}

enum Layers<S> {
    Bad(Vec<u32>),
    /// (state, distance from the initial state) in BFS order, plus the parents.
    Closed(Vec<(S, usize)>, Vec<(usize, u32)>),
}
/// Visits every state whose shortest distance is at most k and checks each one.
fn layers<M: Steps>(m: &M, k: usize) -> Layers<M::S> {
    let mut order = vec![(m.init(), 0)];
    let mut parent = vec![(0, 0)];
    let mut seen = HashSet::from([m.init()]);
    let mut at = 0;
    while at < order.len() {
        let (s, d) = order[at].clone();
        if m.bad(&s) {
            return Layers::Bad(path(&parent, at));
        }
        if d < k {
            for a in 0..m.size(&s) {
                let t = m.step(&s, a);
                if !seen.contains(&t) {
                    seen.insert(t.clone());
                    order.push((t, d + 1));
                    parent.push((at, a));
                }
            }
        }
        at += 1;
    }
    Layers::Closed(order, parent)
}
fn path(parent: &[(usize, u32)], mut at: usize) -> Vec<u32> {
    let mut actions = vec![];
    while at != 0 {
        actions.push(parent[at].1);
        at = parent[at].0;
    }
    actions.reverse();
    actions
}

fn run<M: Steps + Sync + Send + 'static>(a: &[String])
where
    M::S: Send + Sync,
{
    let m = M::new(&a[2], a[3].parse().unwrap(), a[4] == "1");
    let rest: Vec<u64> = a[5..].iter().map(|x| x.parse().unwrap()).collect();
    let k = rest.first().copied().unwrap_or(0) as usize;
    let mut out = std::io::BufWriter::new(std::io::stdout().lock());
    match a[1].as_str() {
        // Bounded to paths of k steps, or the unbounded fixpoint when k is absent.
        "bfs" => {
            let mut c = Free(m).checker().threads(1);
            if !rest.is_empty() {
                // Stateright counts states, not steps, and skips the property check on
                // states AT the target. So k + 1 would leave distance k unchecked.
                c = c.target_max_depth(k + 2);
            }
            let c = c.spawn_bfs().join();
            match c.discovery("safe") {
                Some(p) => println!("FAIL {:?}", p.into_actions()),
                None => println!("PASS {}", c.unique_state_count()),
            }
        }
        // Our own BFS as a baseline. Unlike "bfs" it does not expand distance k.
        "layered" => match layers(&m, k) {
            Layers::Bad(p) => writeln!(out, "FAIL {p:?}").unwrap(),
            Layers::Closed(order, _) => writeln!(out, "PASS {}", order.len()).unwrap(),
        },
        // Header "<visited> <states at depth k>", then the visited states in BFS order.
        // "frontier" prints only those at depth exactly k.
        "frontier" | "visited" => match layers(&m, k) {
            Layers::Bad(p) => writeln!(out, "FAIL {p:?}").unwrap(),
            Layers::Closed(order, _) => {
                let last = order.iter().filter(|x| x.1 == k).count();
                writeln!(out, "OK {} {last}", order.len()).unwrap();
                let skip = if a[1] == "visited" {
                    0
                } else {
                    order.len() - last
                };
                for (s, _) in &order[skip..] {
                    let text: Vec<_> = m.fields(s).iter().map(u64::to_string).collect();
                    writeln!(out, "{}", text.join(" ")).unwrap();
                }
            }
        },
        // Shortest action path to a state given by its fields.
        "path" => match layers(&m, k) {
            Layers::Bad(_) => panic!("unsafe prefix"),
            Layers::Closed(order, parent) => {
                let at = order.iter().position(|(s, _)| m.fields(s) == rest[1..]);
                writeln!(out, "{:?}", path(&parent, at.expect("not visited"))).unwrap()
            }
        },
        // Prints whether the last state is bad, and its fields.
        "replay" => {
            let mut s = m.init();
            for &x in &rest {
                assert!((x as u32) < m.size(&s));
                s = m.step(&s, x as u32);
            }
            writeln!(out, "{} {:?}", m.bad(&s) as u8, m.fields(&s)).unwrap()
        }
        _ => panic!("unknown command"),
    }
}
fn main() {
    let a: Vec<_> = std::env::args().collect();
    match a[2].as_str() {
        "raft" | "reno" => run::<extracted::Slice>(&a),
        _ => run::<engine::Small>(&a),
    }
}
