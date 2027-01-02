//! Depth-free bounded exploration of an existing SRTL model. This file is
//! included by each native workload, without a dependency on the solver crate.
use stateright::Model;
use std::{collections::HashMap, fmt::Debug, hash::Hash, io::Write, path::Path, time::Instant};

pub fn write<M: Model>(
    model: &M,
    depth: usize,
    limit: usize,
    path: &Path,
    bad: impl Fn(&M::State) -> bool,
) -> Result<(), String>
where
    M::State: Eq + Hash + Clone,
    M::Action: Debug,
{
    let start = Instant::now();
    if depth > 256 || limit == 0 {
        return Err("invalid depth or budget".into());
    }
    let mut states = Vec::new();
    let mut index = HashMap::new();
    let mut parents = Vec::new();
    for s in model.init_states() {
        if model.within_boundary(&s) && !index.contains_key(&s) {
            if states.len() >= limit {
                return Err("initial state cap".into());
            }
            index.insert(s.clone(), states.len());
            states.push(s);
            parents.push(None);
        }
    }
    let initial: Vec<_> = (0..states.len()).collect();
    if initial.is_empty() {
        return Err("no initial state".into());
    }
    let mut edges = Vec::new();
    let mut first = 0;
    for _ in 0..depth {
        let end = states.len();
        if first == end {
            break;
        }
        for at in first..end {
            let mut row = Vec::new();
            let mut actions = Vec::new();
            model.actions(&states[at], &mut actions);
            for (pos, a) in actions.into_iter().enumerate() {
                let Some(t) = model.next_state(&states[at], a) else {
                    continue;
                };
                if !model.within_boundary(&t) {
                    continue;
                }
                let id = if let Some(&id) = index.get(&t) {
                    id
                } else {
                    let id = states.len();
                    if id >= limit {
                        return Err(format!("incomplete: {limit} state cap, no graph written"));
                    }
                    index.insert(t.clone(), id);
                    states.push(t);
                    parents.push(Some((at, pos)));
                    id
                };
                row.push(id);
            }
            edges.push(row)
        }
        first = end;
    }
    let expanded = edges.len();
    edges.resize_with(states.len(), Vec::new);
    let labels: Vec<bool> = states.iter().map(&bad).collect();
    let explore_ms = start.elapsed().as_secs_f64() * 1000.;
    let mut path_ids = Vec::new();
    if let Some(mut at) = labels.iter().position(|&v| v) {
        path_ids.push(at);
        while let Some((prev, _)) = parents[at] {
            at = prev;
            path_ids.push(prev)
        }
        path_ids.reverse();
        let mut s = states[at].clone();
        for &id in &path_ids[1..] {
            let mut a = vec![];
            model.actions(&s, &mut a);
            let action = a
                .into_iter()
                .nth(parents[id].unwrap().1)
                .ok_or("missing replay action")?;
            eprintln!("{}: {:?}", id, action);
            s = model.next_state(&s, action).ok_or("disabled replay step")?;
            if s != states[id] {
                return Err("native replay mismatch".into());
            }
        }
        if !bad(&s) {
            return Err("native endpoint mismatch".into());
        }
    }
    let mut out = std::io::BufWriter::new(std::fs::File::create(path).map_err(|e| e.to_string())?);
    writeln!(out,r#"{{"initial":{initial:?},"depth":{depth},"expanded":{expanded},"edges":{edges:?},"bad":{labels:?},"native":{path_ids:?},"explore_ms":{explore_ms}}}"#)
        .and_then(|_|out.flush()).map_err(|e|e.to_string())?;
    eprintln!(
        "{} states, {} edges, {} bad, {:.3} ms native",
        states.len(),
        edges.iter().map(Vec::len).sum::<usize>(),
        labels.iter().filter(|x| **x).count(),
        explore_ms
    );
    Ok(())
}
