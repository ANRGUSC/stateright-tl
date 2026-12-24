//! Records of queries on which something went wrong, for offline reproduction.
use super::{super::*, BackendReport, Columns, LASSO_REVISION, Lowered, worker};
use std::{
    io,
    path::{Path, PathBuf},
};

/// Write `request.bin`, the exact input of a worker, and `bundle.json`, its readable counterpart.
pub(super) fn save<M: Model>(
    directory: &Path,
    g: &Graph<M>,
    fs: &[Fairness<M::State, M::Action>],
    columns: &Columns<M::State, M::Action>,
    p: &Formula<M::State, M::Action>,
    report: &BackendReport,
) -> io::Result<PathBuf> {
    use ltl::Expr;
    use serde_json::json;
    let ids = worker::Ids {
        session: 1,
        graph: 1,
        query: 1,
    };
    let formula = Lowered::new(p).map_err(io::Error::other)?;
    // The predicates of this query were evaluated for it, so this only looks them up.
    let mut request = vec![
        worker::hello_frame(ids),
        worker::graph_frame(ids, g).map_err(io::Error::other)?,
    ];
    request.extend(columns.unsent(ids, &mut Default::default()));
    let nodes = columns
        .numbered(&formula)
        .ok_or_else(|| io::Error::other("the query was not prepared"))?;
    request.push(worker::check_frame(ids, fs, Some(&nodes)));
    if !fs.is_empty() {
        request.push(worker::check_frame(ids, fs, None));
    }
    request.push(worker::finish_frame(ids));
    let atoms: Vec<_> = nodes
        .iter()
        .filter(|n| n.0 == super::query::ATOM)
        .zip(&formula.atoms)
        .map(|(n, f)| match f.0.as_ref() {
            Expr::Atom(name, _, local) => json!({"column": n.1, "name": name, "state": local}),
            _ => unreachable!(),
        })
        .collect();
    let classes: Vec<_> = fs
        .iter()
        .enumerate()
        .map(|(j, f)| json!({"name": f.name, "strong": f.strong, "enabled": 2 * j, "taken": 2 * j + 1}))
        .collect();
    let rows: Vec<Vec<_>> = g
        .out
        .iter()
        .map(|row| {
            row.iter()
                .map(|e| json!([e.to, e.action.is_some()]))
                .collect()
        })
        .collect();
    let record = json!({
        "schema": "stateright.lasso-bundle/1",
        "stateright": env!("CARGO_PKG_VERSION"),
        "lasso": LASSO_REVISION,
        "protocol": worker::PROTOCOL,
        "sources": worker::digest(),
        "reproduce": "stateright-lasso < request.bin > response.bin",
        "graph": {"mode": g.mode, "stats": g.stats, "initial": g.roots, "rows": rows},
        "query": {
            "operators": ["false", "true", "atom", "not", "and", "or", "next", "until", "release"],
            "nodes": nodes.iter().map(|n| [n.0 as u32, n.1, n.2]).collect::<Vec<_>>(),
            "atoms": atoms,
            "fairness": classes,
        },
        "report": report,
    });
    std::fs::create_dir_all(directory)?;
    // Never overwrite another record.
    let path = loop {
        let path = directory.join(format!("query-{:016x}", rand::random::<u64>()));
        match std::fs::create_dir(&path) {
            Err(e) if e.kind() == io::ErrorKind::AlreadyExists => continue,
            other => break other.map(|()| path)?,
        }
    };
    std::fs::write(path.join("request.bin"), request.concat())?;
    std::fs::write(
        path.join("bundle.json"),
        serde_json::to_vec_pretty(&record)?,
    )?;
    Ok(path)
}
