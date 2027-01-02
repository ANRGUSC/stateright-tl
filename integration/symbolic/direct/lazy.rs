//! Solver-directed extraction for arbitrary finite SRTL models.
//! None denotes an unqueried Rust transition, Some([]) a real dead end.
use stateright::Model;
use std::{
    collections::HashMap,
    hash::Hash,
    process::{Command, Stdio},
};

pub fn check<M: Model>(
    m: &M,
    depth: usize,
    limit: usize,
    bad: impl Fn(&M::State) -> bool,
) -> Result<(), String>
where
    M::Action: std::fmt::Debug,
    M::State: Clone + Eq + Hash,
{
    if !(1..=256).contains(&depth) || limit == 0 {
        return Err("invalid lazy depth or cap".into());
    }
    let backend = std::env::var("SRTL_LAZY").map_err(|e| e.to_string())?;
    let worker = std::env::var_os("SRTL_FRONTIER").ok_or("set SRTL_FRONTIER")?;
    let mut states = Vec::new();
    let mut ids = HashMap::new();
    for s in m.init_states() {
        if m.within_boundary(&s) && !ids.contains_key(&s) {
            if states.len() >= limit {
                return Err("unknown: initial cap".into());
            }
            ids.insert(s.clone(), states.len());
            states.push(s);
        }
    }
    if states.is_empty() {
        return Err("no initial states".into());
    }
    let initial: Vec<_> = (0..states.len()).collect();
    let mut rows: Vec<Option<Vec<usize>>> = vec![None; states.len()];
    let mut calls = 0;
    let report = |calls: usize, count: usize, path: Vec<usize>| {
        println!(
            "{}",
            serde_json::json!({"calls":calls,"states":count,"depth":depth,"path":path,"backend":backend})
        );
        Ok(())
    };
    if let Some(i) = states.iter().position(&bad) {
        return report(0, states.len(), vec![i]);
    }
    loop {
        // If a first unseen transition is possible within depth, its source
        // has a known path of length at most depth - 1.
        let mut child = Command::new(&worker)
            .arg(&backend)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .map_err(|e| e.to_string())?;
        serde_json::to_writer(
            child.stdin.take().unwrap(),
            &serde_json::json!({"initial":initial,"rows":rows,"depth":depth-1}),
        )
        .map_err(|e| e.to_string())?;
        let out = child.wait_with_output().map_err(|e| e.to_string())?;
        if !out.status.success() {
            return Err("unknown: frontier solver failed".into());
        }
        calls += 1;
        let mut path: Vec<usize> =
            serde_json::from_slice(&out.stdout).map_err(|e| e.to_string())?;
        let Some(&at) = path.last() else {
            return report(calls, states.len(), path);
        };
        if path.len() > depth
            || !initial.contains(&path[0])
            || rows.get(at) != Some(&None)
            || !path.windows(2).all(|w| {
                rows.get(w[0])
                    .and_then(Option::as_ref)
                    .is_some_and(|r| r.contains(&w[1]))
            })
        {
            return Err("invalid frontier path".into());
        }
        let mut row = Vec::new();
        let mut actions = Vec::new();
        m.actions(&states[at], &mut actions);
        for a in actions {
            let Some(t) = m.next_state(&states[at], a) else {
                continue;
            };
            if !m.within_boundary(&t) {
                continue;
            }
            let j = if let Some(&j) = ids.get(&t) {
                j
            } else {
                let j = states.len();
                if j >= limit {
                    return Err("unknown: state cap".into());
                }
                ids.insert(t.clone(), j);
                states.push(t);
                rows.push(None);
                j
            };
            if bad(&states[j]) {
                path.push(j);
                // Re-run native transitions from the initial state. Retain
                // action descriptions since IDs are local to this invocation.
                for w in path.windows(2) {
                    let mut available = Vec::new();
                    m.actions(&states[w[0]], &mut available);
                    let action = available
                        .into_iter()
                        .find_map(|a| {
                            let label = format!("{a:?}");
                            (m.next_state(&states[w[0]], a).as_ref() == Some(&states[w[1]]))
                                .then_some(label)
                        })
                        .ok_or("native replay failed")?;
                    eprintln!("{action}");
                }
                return report(calls, states.len(), path);
            }
            row.push(j);
        }
        rows[at] = Some(row);
    }
}
