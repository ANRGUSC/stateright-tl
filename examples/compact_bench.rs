//! Benchmarks the public APIs on an exported BFS table. See docs/temporal/compact.md.
use stateright::temporal::{BfsTable, CompactGraph, Ctl, Graph, Limits, Mode, Verdict};
use std::{
    io::{self, Read},
    time::Instant,
};

fn main() {
    let kind = std::env::args()
        .nth(1)
        .expect("standard, compact, or import");
    let mut input = String::new();
    io::stdin().read_to_string(&mut input).unwrap();
    let mut nums = input
        .split_ascii_whitespace()
        .map(|s| s.parse::<usize>().unwrap());
    let n = nums.next().unwrap();
    let mut safe = Vec::with_capacity(n);
    let mut rows = Vec::with_capacity(n);
    for _ in 0..n {
        safe.push(match nums.next().unwrap() {
            0 => false,
            1 => true,
            _ => panic!("expected a bit"),
        });
        let len = nums.next().unwrap();
        let row = nums.by_ref().take(len).collect::<Vec<_>>();
        assert_eq!(row.len(), len);
        rows.push(row);
    }
    assert!(nums.next().is_none());
    let m = rows.iter().map(Vec::len).sum();
    let table = BfsTable(&rows);
    let goal = safe.clone();
    let ag = Ctl::state("safe", move |i: &usize| goal[*i]).ag();
    let mut first = None;
    let mode = Mode::Terminal;
    for rep in 0..4 {
        let start = Instant::now();
        let (build, query, labels, verdict) = if kind == "standard" {
            let graph = Graph::explore(&table, mode, Limits::default()).unwrap();
            let build = start.elapsed();
            for (i, row) in rows.iter().enumerate() {
                assert_eq!(graph.states()[i], i);
                let edges = graph.edges(i);
                assert_eq!(edges.len(), row.len().max(1));
                for (j, &t) in row.iter().enumerate() {
                    assert_eq!(
                        (edges[j].to, edges[j].index, edges[j].action),
                        (t, Some(j), Some(j))
                    );
                }
            }
            let t = Instant::now();
            let labels = graph.ctl_labels(&ag).unwrap();
            let query = t.elapsed();
            let v = graph.invariant(|i| safe[*i]);
            if let Verdict::Violated(trace) = &v {
                assert!(graph.replay(trace));
            }
            (build, query, labels, v)
        } else {
            let graph = match kind.as_str() {
                "compact" => CompactGraph::explore(&table, mode, Limits::default(), n, m),
                "import" => table.import(mode, Limits::default()),
                _ => panic!("unknown mode"),
            }
            .unwrap();
            let build = start.elapsed();
            for (i, row) in rows.iter().enumerate() {
                assert_eq!(graph.states()[i], i);
                let edges = graph.transitions(i);
                assert_eq!(edges.len(), row.len());
                for (j, &t) in row.iter().enumerate() {
                    assert_eq!(edges[j], (t, j));
                }
            }
            let t = Instant::now();
            let labels = graph.ag_labels(|i| safe[*i]).unwrap();
            let query = t.elapsed();
            let v = graph.invariant(|i| safe[*i]);
            if let Verdict::Violated(trace) = &v {
                let mut s = trace.start;
                assert_eq!(s, 0);
                for &(i, k) in &trace.prefix {
                    assert_eq!(s, i);
                    s = rows[i][k];
                }
                assert!(!safe[s] && trace.cycle.is_empty());
            }
            (build, query, labels, v)
        };
        assert_eq!(labels.len(), n);
        assert_eq!(verdict == Verdict::Verified, labels[0]);
        if let Some(previous) = &first {
            assert_eq!(previous, &labels)
        } else {
            println!(
                "labels {}",
                labels
                    .iter()
                    .map(|&x| if x { '1' } else { '0' })
                    .collect::<String>()
            );
            first = Some(labels);
        }
        println!("{rep} {} {}", build.as_nanos(), query.as_nanos());
    }
}
