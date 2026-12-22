//! native-smt noop | ctx | check ENCODING one|square | bfs | fix | smt | race | export | tree | trace
//!   MODEL N DEPTH MUTANT(0|1) [ENCODING [HEAD_START_MS] | actions...]
mod bfs;
mod models;
mod race;
mod smt;
#[cfg(test)]
mod tests;

use bfs::{model, replay, State, Verdict};
use models::{Kind, Proto, Raft, Reno, Small};
use stateright::Model;
use std::time::{Duration, Instant};

const SOLVER_MS: u32 = 50_000;

/// Same text as the `tree` and `replay` modes of the original binaries.
fn row<const N: usize, P: Proto<N>>(p: &P, s: &State<P::C, N>) -> String {
    let mut out: Vec<u64> = s.data.iter().map(|&x| x.into()).collect();
    if N == 3 {
        out.insert(0, s.phase as u64);
        out.push(p.bad(s.phase, s.data).into());
    }
    let out: Vec<_> = out.iter().map(u64::to_string).collect();
    out.join(" ")
}
fn tree<const N: usize, P: Proto<N>>(p: &P, s: State<P::C, N>, depth: usize, path: &str) {
    println!("{path}|{}", row(p, &s));
    if depth > 0 {
        let m = model(p, &Default::default());
        let mut actions = vec![];
        m.actions(&s, &mut actions);
        for a in actions {
            let t = m.next_state(&s, a).unwrap();
            tree(p, t, depth - 1, &format!("{path} {a}"));
        }
    }
}
fn show(v: &Verdict) -> String {
    match v {
        Verdict::Safe { depth, states } => format!(
            "PASS {} {}",
            depth.map_or("unbounded".into(), |d| format!("bounded={d}")),
            states.map_or(String::new(), |s| format!("states={s}"))
        ),
        Verdict::Unsafe(actions) => format!("FAIL {actions:?}"),
        Verdict::Unknown(why) => format!("UNKNOWN {why}"),
    }
}
fn ms(d: Duration) -> f64 {
    d.as_secs_f64() * 1e3
}

fn run<const N: usize, P: Proto<N>>(p: P, a: &[String]) {
    let depth: usize = a[4].parse().unwrap();
    assert!((1..=32).contains(&depth));
    let encoding = || smt::Encoding::parse(&a[6]);
    match a[1].as_str() {
        "tree" => tree(&p, replay(&p, &[]).unwrap(), depth, ""),
        "trace" => {
            let actions: Vec<u32> = a[6..].iter().map(|x| x.parse().unwrap()).collect();
            for k in 1..=actions.len() {
                let s = replay(&p, &actions[..k]).expect("illegal action");
                println!("{}", row(&p, &s));
            }
        }
        "bfs" => println!("{}", show(&bfs::bfs(&p, Some(depth), &Default::default()))),
        "fix" => println!("{}", show(&bfs::bfs(&p, None, &Default::default()))),
        "export" => print!("{}", smt::export(&p, depth, encoding())),
        "smt" => {
            let e = encoding();
            let start = Instant::now();
            let _ctx = z3::Context::thread_local();
            let ctx = start.elapsed();
            let (v, t) = smt::smt(&p, depth, e, SOLVER_MS, &Default::default(), &|| false);
            println!(
                "{} ctx={:.3} unroll={:.3} solve={:.3} total={:.3}",
                show(&v),
                ms(ctx),
                ms(t.unroll),
                ms(t.solve),
                ms(start.elapsed())
            );
        }
        "race" => {
            let head: f64 = a.get(7).map_or(0.0, |x| x.parse().unwrap());
            let head = Duration::from_secs_f64(head / 1e3);
            let o = race::race(&p, depth, encoding(), head, SOLVER_MS);
            println!(
                "{} winner={} decided={:.3} drain={:.3}",
                show(&o.verdict),
                o.winner,
                ms(o.decided),
                ms(o.drain)
            );
        }
        _ => panic!("unknown mode"),
    }
}
fn main() {
    let a: Vec<String> = std::env::args().collect();
    match a[1].as_str() {
        "noop" => println!("ok"),
        "ctx" => {
            let _ctx = z3::Context::thread_local();
            println!("ok");
        }
        // Fixed cost of a first check, on a trivial and a small nonlinear query.
        "check" => {
            use z3::ast::BV;
            let start = Instant::now();
            let s = smt::solver(smt::Encoding::parse(&a[2]), SOLVER_MS);
            let x = BV::new_const("x", 64);
            let y = if a[3] == "square" { x.bvmul(&x) } else { x };
            s.assert(y.eq(BV::from_u64(49, 64)));
            let built = start.elapsed();
            assert_eq!(s.check(), z3::SatResult::Sat);
            let check = start.elapsed() - built;
            println!("ok build={:.3} solve={:.3}", ms(built), ms(check));
        }
        _ => {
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
        }
    }
    // Skip freeing Z3 and the state table: the process is about to end anyway.
    std::process::exit(0);
}
