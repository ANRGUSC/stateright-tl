use srtl_symbolic::{Backend, Expr::*, Options, Problem, Verdict, induction::Answer, workloads};
use std::{
    env,
    path::PathBuf,
    time::{Duration, Instant},
};

// Equal weights, two values, first vote per validator wins.
// Compare incremental counts with an independent recount of stored ballots.
fn tally(n: usize, mutant: bool) -> Problem {
    assert!((3..=16).contains(&n));
    let mut next = Vec::new();
    for i in 0..n {
        let addressed = Eq(Div(Input.into(), 2).into(), Const(i as u64).into());
        let value = Add(Mod(Input.into(), 2).into(), Const(1).into());
        next.push(Ite(
            State(i).into(),
            State(i).into(),
            Ite(addressed.into(), value.into(), Const(0).into()).into(),
        ));
    }
    let mut bad = Const(0);
    for k in 0..2 {
        let mut fresh = Const(0);
        let mut total = Const(0);
        for i in 0..n {
            let hit = Eq(Input.into(), Const((2 * i + k) as u64).into());
            fresh = Ite(
                hit.into(),
                Eq(State(i).into(), Const(0).into()).into(),
                fresh.into(),
            );
            total = Add(
                total.into(),
                Eq(State(i).into(), Const(k as u64 + 1).into()).into(),
            );
        }
        next.push(Add(State(n + k).into(), fresh.into()));
        let quorum = Lt(
            Const(((if mutant { n } else { 2 * n }) / 3) as u64).into(),
            State(n + k).into(),
        );
        bad = Ite(
            quorum.into(),
            Lt(total.into(), Const((2 * n / 3 + 1) as u64).into()).into(),
            bad.into(),
        );
    }
    Problem {
        initial: vec![0; n + 2],
        choices: 2 * n as u64,
        next,
        bad,
    }
}

fn main() {
    let args: Vec<_> = env::args().collect();
    let [_, mode, name, size, depth, variant] = args.as_slice() else {
        panic!("adaptive auto|baseline|portfolio|bfs|manyan raft|reno|tally SIZE DEPTH ok|mutant")
    };
    let n = size.parse().unwrap();
    let d = depth.parse().unwrap();
    let mutant = match variant.as_str() {
        "ok" => false,
        "mutant" => true,
        _ => panic!(),
    };
    let p = if name == "tally" {
        tally(n as usize, mutant)
    } else {
        workloads::build(name, n, mutant).unwrap()
    };
    let opt = Options {
        backend: match mode.as_str() {
            "auto" | "baseline" | "portfolio" => Backend::Auto,
            "bfs" => Backend::Bfs,
            "manyan" => Backend::Manyan,
            _ => panic!(),
        },
        timeout: Duration::from_secs(4),
        ..Options::default()
    };
    let bin =
        (mode == "portfolio").then(|| PathBuf::from(env::var_os("SPOCK").expect("set SPOCK")));
    let start = Instant::now();
    let (result, why) = if mode == "auto" {
        p.dispatch(d, &opt)
    } else {
        p.adaptive(d, &opt, bin.as_deref())
    };
    let us = start.elapsed().as_micros();
    let (status, route) = match result {
        Answer::Proved => ("proved", "Spock".into()),
        Answer::Bounded(out) => {
            let route = format!("{:?}", out.attempts.last().map(|x| x.0));
            match out.verdict {
                Verdict::Violation(ref a) => {
                    assert_eq!(p.replay(a, d), out.verdict);
                    ("violation", route)
                }
                Verdict::SafeThrough(k) => {
                    assert_eq!(k, d);
                    ("bounded", route)
                }
                Verdict::Unknown(_) => {
                    eprintln!("{:?}", out.attempts);
                    ("unknown", route)
                }
            }
        }
    };
    println!(
        "{}",
        serde_json::json!({"status":status,"route":route,"reason":why,"us":us})
    );
}
