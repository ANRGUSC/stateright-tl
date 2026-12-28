//! Internal worker. Reachability of pending expansion requests, not model safety.
use serde::Deserialize;
use srtl_symbolic::{Backend, Options, Verdict, graph::Graph};

#[derive(Deserialize)]
struct Request {
    initial: Vec<usize>,
    rows: Vec<Option<Vec<usize>>>,
    depth: usize,
}
fn main() -> Result<(), String> {
    let backend = match std::env::args().nth(1).as_deref() {
        Some("z3") => Backend::Z3,
        Some("manyan") => Backend::Manyan,
        _ => return Err("expected z3 or manyan".into()),
    };
    let r: Request = serde_json::from_reader(std::io::stdin()).map_err(|e| e.to_string())?;
    let g = Graph {
        initial: r.initial,
        depth: r.depth,
        bad: r.rows.iter().map(Option::is_none).collect(),
        edges: r.rows.into_iter().map(Option::unwrap_or_default).collect(),
    };
    let path = match g
        .check(&Options {
            backend,
            ..Default::default()
        })
        .verdict
    {
        Verdict::SafeThrough(_) => Vec::new(),
        Verdict::Violation(path) => path,
        Verdict::Unknown(e) => return Err(e),
    };
    println!("{path:?}");
    Ok(())
}
