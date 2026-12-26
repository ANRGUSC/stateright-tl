//! Bounded state safety on a snapshot of a native SRTL model.
//! The snapshot exporter is trusted for the transition relation and labels.
use crate::{Backend, Options, Outcome, Verdict, graph_solvers};
use serde_json::Value;
use std::{collections::VecDeque, time::Instant};

#[derive(Debug)]
pub struct Graph {
    pub initial: Vec<usize>,
    pub edges: Vec<Vec<usize>>,
    pub bad: Vec<bool>,
    pub depth: usize,
}

impl Graph {
    pub fn parse(mut v: Value) -> Result<Self, String> {
        fn field<T: serde::de::DeserializeOwned>(v: &mut Value, key: &str) -> Result<T, String> {
            serde_json::from_value(
                v.get_mut(key)
                    .ok_or_else(|| format!("missing {key}"))?
                    .take(),
            )
            .map_err(|e| format!("{key}: {e}"))
        }
        let expanded: usize = field(&mut v, "expanded")?;
        let g = Self {
            initial: field(&mut v, "initial")?,
            edges: field(&mut v, "edges")?,
            bad: field(&mut v, "bad")?,
            depth: field(&mut v, "depth")?,
        };
        g.validate()?;
        if expanded > g.edges.len() {
            return Err("invalid expansion count".into());
        }
        let mut queue = VecDeque::new();
        let mut seen = vec![false; g.edges.len()];
        for &s in &g.initial {
            queue.push_back((s, 0));
            seen[s] = true
        }
        while let Some((s, d)) = queue.pop_front() {
            if d == g.depth {
                continue;
            }
            if s >= expanded {
                return Err("incomplete graph before requested depth".into());
            }
            for &t in &g.edges[s] {
                if !seen[t] {
                    seen[t] = true;
                    queue.push_back((t, d + 1))
                }
            }
        }
        Ok(g)
    }

    fn validate(&self) -> Result<(), String> {
        let n = self.edges.len();
        if self.depth > 256
            || self.initial.is_empty()
            || self.bad.len() != n
            || self
                .initial
                .iter()
                .chain(self.edges.iter().flatten())
                .any(|&s| s >= n)
        {
            Err("invalid graph shape, depth or state ID".into())
        } else {
            Ok(())
        }
    }

    fn valid_path(&self, path: &[u64]) -> bool {
        !path.is_empty()
            && path.len() <= self.depth + 1
            && path.iter().all(|&s| s < self.edges.len() as u64)
            && self.initial.contains(&(path[0] as usize))
            && path
                .windows(2)
                .all(|st| self.edges[st[0] as usize].contains(&(st[1] as usize)))
            && self.bad[*path.last().unwrap() as usize]
    }

    fn bfs(&self, start: Instant, opt: &Options) -> Verdict {
        let mut q = VecDeque::new();
        let mut parent = vec![usize::MAX; self.edges.len()];
        for &s in &self.initial {
            parent[s] = s;
            q.push_back((s, 0))
        }
        while let Some((s, d)) = q.pop_front() {
            if start.elapsed() >= opt.timeout {
                return Verdict::Unknown("graph timeout".into());
            }
            if self.bad[s] {
                let mut ids = vec![s as u64];
                let mut t = s;
                while parent[t] != t {
                    t = parent[t];
                    ids.push(t as u64)
                }
                ids.reverse();
                return Verdict::Violation(ids);
            }
            if d == self.depth {
                continue;
            }
            for &t in &self.edges[s] {
                if parent[t] == usize::MAX {
                    parent[t] = s;
                    q.push_back((t, d + 1))
                }
            }
        }
        Verdict::SafeThrough(self.depth)
    }

    /// A graph violation contains state IDs including the initial state.
    /// No solver can avoid exploration once the input is a materialized graph.
    pub fn check(&self, opt: &Options) -> Outcome {
        let start = Instant::now();
        let (engine, why) = match opt.backend {
            Backend::Auto => (Backend::Bfs, "explicit graph already available"),
            b => (b, "explicit request"),
        };
        let mut verdict = match self.validate() {
            Err(e) => Verdict::Unknown(e),
            _ if opt.timeout.is_zero() => Verdict::Unknown("zero budget".into()),
            _ if engine == Backend::Bfs => self.bfs(start, opt),
            _ => {
                let path = if engine == Backend::Manyan {
                    &opt.manyan
                } else {
                    &opt.z3
                };
                match path {
                    Some(bin) => graph_solvers::solve(
                        self,
                        engine,
                        bin,
                        opt.timeout.saturating_sub(start.elapsed()),
                    ),
                    None => Verdict::Unknown("solver not configured".into()),
                }
            }
        };
        if let Verdict::Violation(ids) = &verdict {
            if !self.valid_path(ids) {
                verdict = Verdict::Unknown("path failed graph replay".into())
            }
        }
        Outcome {
            attempts: vec![(engine, why.into())],
            verdict,
        }
    }
}
