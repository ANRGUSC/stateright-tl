//! planner plain | trace FILE | smt ENC FILE | terms ENC | plan RULE ENC PAUSE(0|1) SMT_MS CAP
//! with MODEL N DEPTH MUTANT(0|1) between the mode and its arguments, or
//! planner offline, reading "rule bound series" or "predict:MS bound series" lines.
#[allow(dead_code)]
#[path = "../../native/src/bfs.rs"]
mod bfs;
#[path = "../../native/src/models.rs"]
mod models;
mod plan;
mod probe;
#[allow(dead_code)]
mod smt;
#[cfg(test)]
mod tests;

use bfs::Verdict;
use models::{Kind, Proto, Raft, Reno, Small};
use plan::{Limits, Rule};
use probe::{Progress, Sample};
use std::cell::RefCell;
use std::collections::HashSet;
use std::io::Write;
use std::time::{Duration, Instant};
use z3::ast::{Ast, Dynamic};

const SOLVER_MS: u32 = 50_000;

fn show(v: &Verdict) -> String {
    match v {
        Verdict::Safe { depth, states } => format!(
            "PASS {} states={}",
            depth.map_or("unbounded".into(), |d| format!("bounded={d}")),
            states.map_or("-".into(), |s| s.to_string())
        ),
        Verdict::Unsafe(actions) => format!("FAIL {actions:?}"),
        Verdict::Unknown(why) => format!("UNKNOWN {why}"),
    }
}
fn ms(d: Duration) -> f64 {
    d.as_secs_f64() * 1e3
}
/// User and system time of all threads of this process so far.
fn cpu_ms() -> f64 {
    let mut t = libc::timespec {
        tv_sec: 0,
        tv_nsec: 0,
    };
    // SAFETY: the pointer is valid for the whole call.
    let r = unsafe { libc::clock_gettime(libc::CLOCK_PROCESS_CPUTIME_ID, &mut t) };
    assert_eq!(r, 0);
    t.tv_sec as f64 * 1e3 + t.tv_nsec as f64 / 1e6
}
/// Appends "pid data". The runner keeps the lines whose pid it accepted.
fn log(file: &str, data: &[String]) {
    let mut f = std::fs::OpenOptions::new();
    let mut f = f.append(true).create(true).open(file).unwrap();
    writeln!(f, "{} {}", std::process::id(), data.join(";")).unwrap();
}
/// "ms,unique,generated,expanded;...|closed;closed;..."
fn encode(seen: &Progress) -> String {
    let sample = |s: &Sample| {
        let Sample { ms, unique, .. } = s;
        format!("{ms:.2},{unique},{},{}", s.generated, s.expanded)
    };
    let samples: Vec<_> = seen.samples.iter().map(sample).collect();
    let closed: Vec<_> = seen.closed.iter().map(usize::to_string).collect();
    format!("{}|{}", samples.join(";"), closed.join(";"))
}
fn decode(s: &str) -> Progress {
    let (samples, closed) = s.split_once('|').unwrap();
    let sample = |s: &str| {
        let v: Vec<&str> = s.split(',').collect();
        let n = |i: usize| v[i].parse().unwrap();
        Sample {
            ms: v[0].parse().unwrap(),
            unique: n(1),
            generated: n(2),
            expanded: n(3),
        }
    };
    Progress {
        samples: samples.split(';').map(sample).collect(),
        closed: closed.split(';').map(|x| x.parse().unwrap()).collect(),
    }
}
/// What was known at sample i. A layer's size is known once the one before is expanded.
fn prefix(all: &Progress, i: usize) -> Progress {
    let samples = all.samples[..=i].to_vec();
    let done = samples[i].expanded;
    let known = 1 + all.closed.iter().filter(|&&c| c <= done).count();
    Progress {
        samples,
        closed: all.closed[..known.min(all.closed.len())].to_vec(),
    }
}

/// Distinct Z3 nodes in the unrolled constraints and properties.
fn term_nodes<const N: usize, P: Proto<N>>(p: &P, depth: usize, e: smt::Encoding) -> usize {
    let mut u = smt::Unroll::new(p, e);
    let mut todo = vec![Dynamic::from_ast(&u.bad())];
    for _ in 0..depth {
        let (constraint, guard) = u.extend();
        todo.extend([&constraint, &guard, &u.bad()].map(|x| Dynamic::from_ast(x)));
    }
    let mut seen = HashSet::new();
    while let Some(x) = todo.pop() {
        if seen.insert(x.clone()) {
            todo.extend(x.children());
        }
    }
    seen.len()
}

fn run<const N: usize, P: Proto<N>>(p: P, a: &[String]) {
    let depth: usize = a[4].parse().unwrap();
    assert!((1..=32).contains(&depth));
    let encoding = |i: usize| smt::Encoding::parse(&a[i]);
    let (start, cpu) = (Instant::now(), cpu_ms());
    let (line, wall) = match a[1].as_str() {
        "plain" => (
            show(&bfs::bfs(&p, Some(depth), &Default::default())),
            ms(start.elapsed()),
        ),
        "trace" => {
            let mut seen = Progress::default();
            let keep = |s: &Progress| seen = s.clone();
            let v = probe::bfs(&p, depth, usize::MAX, &Default::default(), keep);
            let wall = ms(start.elapsed());
            log(&a[6], &[encode(&seen)]);
            (show(&v), wall)
        }
        "smt" => {
            let _ctx = z3::Context::thread_local();
            let ctx = ms(start.elapsed());
            // smt() polls this at the start of every depth.
            let splits = RefCell::new(vec![]);
            let mark = || {
                splits
                    .borrow_mut()
                    .push(format!("{:.3}", ms(start.elapsed())));
                false
            };
            let (v, t) = smt::smt(
                &p,
                depth,
                encoding(6),
                SOLVER_MS,
                &Default::default(),
                &mark,
            );
            let wall = ms(start.elapsed());
            splits.borrow_mut().push(format!("{wall:.3}"));
            log(&a[7], &splits.borrow());
            let (unroll, solve) = (ms(t.unroll), ms(t.solve));
            let text = format!(
                "{} ctx={ctx:.3} unroll={unroll:.3} solve={solve:.3}",
                show(&v)
            );
            (text, wall)
        }
        "terms" => {
            let e = encoding(6);
            let nodes = term_nodes(&p, depth, e);
            println!("PASS width={} nodes={nodes}", e.width(&p));
            return;
        }
        "plan" => {
            let limits = Limits {
                smt_ms: a[9].parse().unwrap(),
                states: a[10].parse().unwrap(),
            };
            let o = plan::plan(
                &p,
                depth,
                encoding(7),
                Rule::parse(&a[6]),
                a[8] == "1",
                &limits,
            );
            let started = o.smt_started.map_or(-1.0, ms);
            let text = format!(
                "{} winner={} started={started:.3}",
                show(&o.verdict),
                o.winner
            );
            (text, ms(o.decided))
        }
        _ => panic!("unknown mode"),
    };
    let cpu = cpu_ms() - cpu;
    println!("{line} ms={wall:.3} cpu={cpu:.3} id={}", std::process::id());
}

/// Replays recorded series through the same rules the live scheduler uses.
fn offline() {
    for line in std::io::stdin().lines() {
        let line = line.unwrap();
        let f: Vec<&str> = line.split(' ').collect();
        let (bound, all) = (f[1].parse().unwrap(), decode(f[2]));
        // Sample 0 is the synthetic start, before the live scheduler first looks.
        let hit = |test: &dyn Fn(&Progress) -> bool| {
            let mut seen = (1..all.samples.len()).map(|i| prefix(&all, i));
            seen.find(|s| test(s))
        };
        let at = |s: &Progress| s.samples.last().unwrap().ms;
        let answer = if let Some(t) = f[0].strip_prefix("predict:") {
            let t: f64 = t.parse().unwrap();
            hit(&|s| at(s) >= t).map(|s| format!("{} {}", at(&s), plan::remaining_ms(&s, bound)))
        } else {
            let rule = Rule::parse(f[0]);
            hit(&|s| rule.fires(s, bound)).map(|s| at(&s).to_string())
        };
        println!("{}", answer.unwrap_or("never".into()));
    }
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    if a[1] == "offline" {
        return offline();
    }
    let n: u32 = a[3].parse().unwrap();
    let mutant = a[5] == "1";
    let small = |kind| Small::new(kind, n, mutant);
    if a[2] == "raft" || a[2] == "reno" {
        assert!((1..=4096).contains(&n));
    }
    match a[2].as_str() {
        "ack" => run(small(Kind::Ack), &a),
        "allocation" => run(small(Kind::Allocation), &a),
        "queue" => run(small(Kind::Queue), &a),
        "monitor" => run(small(Kind::Monitor), &a),
        "lock" => run(small(Kind::Lock), &a),
        "raft" => run(Raft { size: n, mutant }, &a),
        "reno" => run(Reno { size: n, mutant }, &a),
        _ => panic!("unknown model"),
    }
    // Skip freeing Z3 and the state table: the process is about to end anyway.
    std::process::exit(0);
}
