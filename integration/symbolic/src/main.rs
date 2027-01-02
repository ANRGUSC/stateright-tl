use srtl_symbolic::{Backend, Options, Verdict, workloads};
use std::{
    process::ExitCode,
    time::{Duration, Instant},
};

fn run() -> Result<u8, String> {
    let args: Vec<_> = std::env::args().skip(1).collect();
    if !(4..=6).contains(&args.len()) {
        return Err("usage: srtl-symbolic auto|bfs|manyan|z3 raft|reno|ring CHOICES DEPTH [ok|mutant] [timeout_ms]".into());
    }
    let backend = match args[0].as_str() {
        "auto" => Backend::Auto,
        "bfs" => Backend::Bfs,
        "manyan" => Backend::Manyan,
        "z3" => Backend::Z3,
        _ => return Err("unknown backend".into()),
    };
    let mutant = match args.get(4).map(String::as_str) {
        Some("ok") | None => false,
        Some("mutant") => true,
        _ => return Err("expected ok or mutant".into()),
    };
    let problem = workloads::build(
        &args[1],
        args[2].parse().map_err(|_| "invalid choices")?,
        mutant,
    )?;
    let depth = args[3].parse().map_err(|_| "invalid depth")?;
    let timeout = Duration::from_millis(
        args.get(5)
            .map_or(Ok(10000), |x| x.parse())
            .map_err(|_| "invalid timeout")?,
    );
    let options = Options {
        backend,
        timeout,
        ..Options::default()
    };
    let start = Instant::now();
    let (answer, policy) = problem.dispatch(depth, &options);
    let result = match answer {
        srtl_symbolic::induction::Answer::Bounded(out) => out,
        srtl_symbolic::induction::Answer::Proved => {
            println!(
                "{}",
                serde_json::json!({"verdict":"proved","depth":depth,"attempts":[{"backend":"Spock","reason":policy}],"inputs":[],"error":null,"ms":start.elapsed().as_secs_f64()*1000.})
            );
            return Ok(0);
        }
    };
    let ms = start.elapsed().as_secs_f64() * 1000.;
    let (code, status, witness, error) = match result.verdict {
        Verdict::Violation(a) => (1, "violation", a, None),
        Verdict::SafeThrough(_) => (0, "safe_through", vec![], None),
        Verdict::Unknown(e) => (2, "unknown", vec![], Some(e)),
    };
    let attempts: Vec<_> = result
        .attempts
        .iter()
        .map(|(b, r)| serde_json::json!({"backend":format!("{b:?}"),"reason":r}))
        .collect();
    println!(
        "{}",
        serde_json::json!({"policy":policy,"verdict":status,"depth":depth,"attempts":attempts,"inputs":witness,"error":error,"ms":ms})
    );
    Ok(code)
}
fn main() -> ExitCode {
    match run() {
        Ok(n) => n.into(),
        Err(e) => {
            eprintln!("{e}");
            2.into()
        }
    }
}
