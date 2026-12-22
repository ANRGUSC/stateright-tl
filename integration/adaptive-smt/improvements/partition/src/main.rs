//! partition solve|reach|diff|info|select MODEL WIDTH MUTANT ...
mod model;
mod select;
mod symbolic;
use model::{low, Model, Vars, N};
use std::collections::{HashMap, HashSet, VecDeque};
use std::hash::{BuildHasherDefault, Hasher};
use std::time::{Duration, Instant};
use symbolic::Engine;

pub enum Verdict {
    /// Proved at a fixpoint, so for every depth, at the given width.
    Safe,
    Violation(Vec<(usize, u32)>),
    Unknown(&'static str),
}
#[derive(Default)]
pub struct Stats {
    pub nodes: u64,
    pub states: u64,
    pub transitions: u64,
    pub queries: u64,
    pub quantified: u64,
    pub projections: u64,
    pub qe2: u64,
    pub residual: u64,
    pub solve: Duration,
    pub project: Duration,
}

#[derive(Default)]
struct Mix(u64);
impl Hasher for Mix {
    fn finish(&self) -> u64 {
        self.0
    }
    fn write(&mut self, _: &[u8]) {
        unreachable!()
    }
    fn write_u64(&mut self, x: u64) {
        let y = (x ^ (x >> 32)).wrapping_mul(0x9e37_79b9_7f4a_7c15);
        self.0 = y ^ (y >> 29);
    }
}
type Parents = HashMap<u64, u64, BuildHasherDefault<Mix>>;
/// About 1.1 GB of hash table while growing.
const MAX_STATES: usize = 28_000_000;

fn pack(m: &Model, s: &Vars<u32>) -> u64 {
    let mut out = 0;
    for (v, x) in m.vars.iter().enumerate().rev() {
        out = out << x.width | s[v] as u64;
    }
    out
}
fn unpack(m: &Model, mut p: u64) -> Vars<u32> {
    let mut s = [0; N];
    for (v, x) in m.vars.iter().enumerate() {
        s[v] = p as u32 & low(x.width);
        p >>= x.width;
    }
    s
}
/// Truncated native successor, or None if disabled. The flag is a bad edge.
fn native(m: &Model, op: usize, i: u32, s: &Vars<u32>) -> Option<(Vars<u32>, bool)> {
    let mut r = m.step(op, &i, s);
    for (v, x) in m.vars.iter().enumerate() {
        r.next[v] &= low(x.width);
    }
    (r.guard != 0).then_some((r.next, r.bad != 0))
}

/// Exact breadth-first search over packed states, enumerating every payload.
/// Keys are whole states, so there is no fingerprint collision assumption.
fn explicit(m: &Model, stats: &mut Stats) -> (Verdict, Parents) {
    let mut seen = Parents::default();
    let mut queue = VecDeque::from([pack(m, &m.init)]);
    seen.insert(queue[0], u64::MAX);
    let trail = |seen: &Parents, mut at: u64, last: Option<(usize, u32)>| {
        let mut path: Vec<_> = last.into_iter().collect();
        while seen[&at] != u64::MAX {
            let from = unpack(m, seen[&at]);
            let act = (0..m.ops.len())
                .flat_map(|op| (0..1 << m.ops[op]).map(move |i| (op, i)))
                .find(|&(op, i)| native(m, op, i, &from).is_some_and(|t| pack(m, &t.0) == at));
            path.push(act.unwrap());
            at = seen[&at];
        }
        path.reverse();
        Verdict::Violation(path)
    };
    if m.bad(&m.init) != 0 {
        return (Verdict::Violation(vec![]), seen);
    }
    while let Some(p) = queue.pop_front() {
        let s = unpack(m, p);
        for (op, &w) in m.ops.iter().enumerate() {
            for i in 0..1u32 << w {
                let Some((t, bad)) = native(m, op, i, &s) else { continue };
                stats.transitions += 1;
                if bad {
                    return (trail(&seen, p, Some((op, i))), seen);
                }
                let q = pack(m, &t);
                if let std::collections::hash_map::Entry::Vacant(slot) = seen.entry(q) {
                    slot.insert(p);
                    if m.bad(&t) != 0 {
                        return (trail(&seen, q, None), seen);
                    }
                    queue.push_back(q);
                }
            }
        }
        if seen.len() > MAX_STATES {
            return (Verdict::Unknown("memory"), seen);
        }
    }
    stats.states = seen.len() as u64;
    (Verdict::Safe, seen)
}

/// Accept a violation only after replaying it with the native step function.
fn replay(m: &Model, path: &[(usize, u32)]) {
    let mut s = m.init;
    let mut violated = m.bad(&s) != 0;
    for (k, &(op, i)) in path.iter().enumerate() {
        assert!(!violated && i <= low(m.ops[op]), "malformed witness at {k}");
        let (t, bad) = native(m, op, i, &s).expect("disabled action in witness");
        violated = bad || m.bad(&t) != 0;
        s = t;
    }
    assert!(violated, "witness does not violate the property");
}

/// Returns 0 safe, 1 replayed violation, 2 unknown.
pub fn solve(m: &Model, mask: u32, verbose: bool) -> u8 {
    let start = Instant::now();
    let (verdict, stats) = if mask == m.full() {
        let mut stats = Stats::default();
        (explicit(m, &mut stats).0, stats)
    } else {
        let mut engine = Engine::new(m, mask);
        (engine.run().0, engine.stats)
    };
    let (word, code) = match verdict {
        Verdict::Safe => ("SAFE unbounded".to_string(), 0),
        Verdict::Violation(path) => {
            replay(m, &path);
            (format!("VIOLATION replayed {}", path.len()), 1)
        }
        Verdict::Unknown(why) => (format!("UNKNOWN {why}"), 2),
    };
    if verbose {
        println!(
            "{word} nodes={} explicit={} transitions={} queries={} quantified={} projections={} \
             qe2={} residual={} solve_ms={:.1} project_ms={:.1} total_ms={:.1} verdict={}",
            stats.nodes,
            stats.states,
            stats.transitions,
            stats.queries,
            stats.quantified,
            stats.projections,
            stats.qe2,
            stats.residual,
            stats.solve.as_secs_f64() * 1e3,
            stats.project.as_secs_f64() * 1e3,
            start.elapsed().as_secs_f64() * 1e3,
            word.split(' ').next().unwrap()
        );
    }
    code
}

/// Compare the exact reachable set of one mask with concrete BFS.
fn reach(m: &Model, mask: u32) {
    let (verdict, seen) = explicit(m, &mut Stats::default());
    assert!(matches!(verdict, Verdict::Safe));
    let mut engine = Engine::new(m, mask);
    let (verdict, sets) = engine.run();
    assert!(matches!(verdict, Verdict::Safe));
    let states = engine.concretize(sets);
    let unique: HashSet<u64> = states.iter().map(|s| pack(m, s)).collect();
    assert_eq!(unique.len(), states.len(), "duplicate concretization");
    assert!(unique.len() == seen.len() && unique.iter().all(|p| seen.contains_key(p)));
    println!("EQUAL {}", unique.len());
}

/// Symbolic step on constants against the native step, for every payload and
/// every state built from the smallest and largest values of each variable.
fn diff(m: &Model) {
    let engine = Engine::new(m, 0);
    let mut states = vec![[0u32; N]];
    for (v, x) in m.vars.iter().enumerate() {
        let top = low(x.width);
        let picks: Vec<u32> = (0..=top).filter(|&k| k < 5 || k + 2 > top).collect();
        states = states
            .iter()
            .flat_map(|s| {
                picks.iter().map(move |&k| {
                    let mut t = *s;
                    t[v] = k;
                    t
                })
            })
            .collect();
    }
    let mut count = 0;
    for s in &states {
        for op in 0..m.ops.len() {
            for i in 0..1u32 << m.ops[op] {
                let (guard, next, bad) = engine.constant_step(op, i, s);
                let mut r = m.step(op, &i, s);
                m.vars.iter().enumerate().for_each(|(v, x)| r.next[v] &= low(x.width));
                r.next[m.vars.len()..].fill(0);
                assert_eq!((guard, next, bad), (r.guard != 0, r.next, r.bad != 0));
                count += 1;
            }
        }
    }
    println!("EQUAL {count}");
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let m = Model::new(&a[2], a[3].parse().unwrap(), a[4] == "1");
    let mask = || a[5].parse::<u32>().ok().filter(|&x| x <= m.full()).expect("mask");
    match a[1].as_str() {
        "solve" => std::process::exit(solve(&m, mask(), true) as i32),
        "reach" => reach(&m, mask()),
        "diff" => diff(&m),
        "info" => {
            let names: Vec<_> = m.vars.iter().map(|v| v.name).collect();
            let h = Engine::new(&m, 0).heuristic();
            println!("{} {} {} {}", names.join(","), m.full(), m.natural(), h);
        }
        "select" => std::process::exit(select::select(&m, &a[5]) as i32),
        _ => panic!("unknown command"),
    }
}

#[test]
#[should_panic(expected = "witness does not violate")]
fn replay_rejects_a_safe_path() {
    replay(&Model::new("raft", 4, true), &[(0, 1)]);
}
