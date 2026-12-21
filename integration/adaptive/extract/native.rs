use stateright::{Checker, Model, Property};
type Instant = ();
#[derive(Clone, Debug, Hash, Eq, PartialEq)]
struct Progress {
    matched: u64,
    next_idx: u64,
    paused: bool,
}
#[derive(Clone, Debug, Hash, Eq, PartialEq)]
struct Reno {
    cwnd: usize,
    mss: usize,
    ssthresh: usize,
    rwnd: usize,
    in_fast_recovery: bool,
    in_rto_recovery: bool,
}
include!(env!("EXTRACTED_METHODS"));

#[derive(Clone, Debug, Hash, Eq, PartialEq)]
enum Component {
    Raft(Progress),
    Tcp(Reno),
}
#[derive(Clone, Debug, Hash, Eq, PartialEq)]
struct State {
    depth: u32,
    inner: Component,
    bad: bool,
}
struct Case {
    raft: bool,
    size: u32,
    depth: u32,
    mutant: bool,
}
impl Model for Case {
    type State = State;
    type Action = u32;
    fn init_states(&self) -> Vec<State> {
        let inner = if self.raft {
            Component::Raft(Progress {
                matched: 3,
                next_idx: 5,
                paused: true,
            })
        } else {
            Component::Tcp(Reno {
                cwnd: 2048,
                mss: 1024,
                ssthresh: usize::MAX,
                rwnd: 65536,
                in_fast_recovery: false,
                in_rto_recovery: false,
            })
        };
        vec![State {
            inner,
            depth: 0,
            bad: false,
        }]
    }
    fn actions(&self, s: &State, out: &mut Vec<u32>) {
        if s.depth < self.depth {
            out.extend(0..self.size)
        }
    }
    fn next_state(&self, s: &State, a: u32) -> Option<State> {
        if a >= self.size || s.depth >= self.depth {
            return None;
        }
        let mut t = s.clone();
        t.depth += 1;
        match &mut t.inner {
            Component::Raft(p) => {
                let prev = (p.matched, p.next_idx, p.paused);
                let n = a as u64;
                let advanced = p.maybe_update(n);
                if self.mutant && advanced {
                    p.paused = true
                }
                t.bad = p.matched != prev.0.max(n)
                    || p.next_idx != prev.1.max(n + 1)
                    || advanced != (p.matched != prev.0)
                    || p.paused != (prev.2 && !advanced);
            }
            Component::Tcp(p) => {
                let old = p.clone();
                let flight = (a as usize / 2) * 1024;
                if a & 1 == 0 {
                    p.on_loss((), flight)
                } else {
                    p.on_rto((), flight)
                }
                if self.mutant && a & 1 == 1 && old.in_rto_recovery {
                    p.ssthresh = 0
                }
                t.bad = p.ssthresh < 2 * p.mss
                    || p.cwnd < p.mss
                    || (a & 1 == 1
                        && (p.cwnd != p.mss
                            || !p.in_rto_recovery
                            || p.in_fast_recovery
                            || (old.in_rto_recovery && p.ssthresh != old.ssthresh)))
                    || (a & 1 == 0 && (!p.in_fast_recovery || (old.in_fast_recovery && *p != old)));
            }
        }
        Some(t)
    }
    fn properties(&self) -> Vec<Property<Self>> {
        vec![Property::<Self>::always("safe", |_, s| !s.bad)]
    }
}
fn show(s: &State, path: &str) {
    print!("{path}|");
    match &s.inner {
        Component::Raft(p) => print!("{} {} {}", p.matched, p.next_idx, p.paused as u8),
        Component::Tcp(p) => print!(
            "{} {} {} {} {} {}",
            p.cwnd, p.mss, p.ssthresh, p.rwnd, p.in_fast_recovery as u8, p.in_rto_recovery as u8
        ),
    }
    println!(" {}", s.bad as u8)
}
fn tree(m: &Case, s: State, path: &str) {
    show(&s, path);
    let mut acts = vec![];
    m.actions(&s, &mut acts);
    for a in acts {
        tree(m, m.next_state(&s, a).unwrap(), &format!("{path} {a}"))
    }
}
fn main() {
    assert_eq!(usize::BITS, 64);
    let args: Vec<_> = std::env::args().collect();
    let m = Case {
        raft: match args[2].as_str() {
            "raft" => true,
            "reno" => false,
            _ => panic!(),
        },
        size: args[3].parse().unwrap(),
        depth: args[4].parse().unwrap(),
        mutant: args[5] == "1",
    };
    assert!((1..=4096).contains(&m.size) && (1..=16).contains(&m.depth));
    match args[1].as_str() {
        "tree" => {
            assert!(m.size <= 16 && m.depth <= 4);
            tree(&m, m.init_states().remove(0), "")
        }
        "replay" => {
            let mut s = m.init_states().remove(0);
            for a in &args[6..] {
                s = m.next_state(&s, a.parse().unwrap()).unwrap();
                show(&s, "")
            }
            assert!(s.bad);
        }
        "bfs" => {
            let c = m.checker().threads(1).spawn_bfs().join();
            assert!(c.is_done());
            if let Some(path) = c.discovery("safe") {
                println!("FAIL {:?}", path.into_actions())
            } else {
                println!("PASS {}", c.unique_state_count())
            }
        }
        _ => panic!(),
    }
}
