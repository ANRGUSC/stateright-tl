use srtl_symbolic::{Backend, Options, Verdict, graph::Graph};
use std::{
    process::ExitCode,
    time::{Duration, Instant},
};
fn run() -> Result<u8, String> {
    let args: Vec<_> = std::env::args().collect();
    if !(3..=5).contains(&args.len()) {
        return Err("consensus auto|bfs|manyan|z3 GRAPH [timeout_ms] [depth]".into());
    }
    let backend = match args[1].as_str() {
        "auto" => Backend::Auto,
        "bfs" => Backend::Bfs,
        "manyan" => Backend::Manyan,
        "z3" => Backend::Z3,
        _ => return Err("invalid backend".into()),
    };
    let timeout = Duration::from_millis(
        args.get(3)
            .map_or(Ok(5000), |s| s.parse())
            .map_err(|_| "invalid timeout")?,
    );
    let opt = Options {
        backend,
        timeout,
        ..Options::default()
    };
    let start = Instant::now();
    let mut g = Graph::parse(
        serde_json::from_slice(&std::fs::read(&args[2]).map_err(|e| e.to_string())?)
            .map_err(|e| e.to_string())?,
    )?;
    if let Some(s) = args.get(4) {
        let k = s.parse().map_err(|_| "invalid depth")?;
        if k > g.depth {
            return Err("depth exceeds native export".into());
        }
        g.depth = k;
    }
    let parse_ms = start.elapsed().as_secs_f64() * 1000.;
    let begin = Instant::now();
    let outcome = g.check(&opt);
    let check_ms = begin.elapsed().as_secs_f64() * 1000.;
    let (status, path, error, code) = match outcome.verdict {
        Verdict::SafeThrough(_) => ("safe_through", vec![], None, 0),
        Verdict::Violation(ids) => ("violation", ids, None, 1),
        Verdict::Unknown(e) => ("unknown", vec![], Some(e), 2),
    };
    let (chosen, reason) = &outcome.attempts[0];
    println!(
        "{}",
        serde_json::json!({"backend":format!("{chosen:?}"),"reason":reason,"depth":g.depth,"verdict":status,"path":path,"error":error,"parse_ms":parse_ms,"check_ms":check_ms})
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
