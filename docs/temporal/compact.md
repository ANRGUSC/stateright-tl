# Compact storage for state safety

Enable the existing `temporal` feature. The opt-in type leaves `Graph::explore` and the borrowed edge slice API unchanged.

```rust
use stateright::temporal::{BfsTable, CompactGraph, Limits, Mode, Verdict};

let rows = vec![vec![1, 1], vec![2], vec![]];
let model = BfsTable(&rows);
let g = CompactGraph::explore(&model, Mode::Terminal, Limits::default(), 3, 3)?;
assert_eq!(g.transitions(0), &[(1, 0), (1, 1)]);
assert_eq!(g.ag_labels(|s| *s != 2)?, [false; 3]);
let Verdict::Violated(trace) = g.invariant(|s| *s != 2) else { panic!() };
assert!(g.into_graph().replay(&trace));

// Already numbered by BFS discovery from root 0.
let imported = model.import(Mode::Terminal, Limits::default())?;
assert_eq!(imported.stats().edges, 4); // includes the terminal stutter
# Ok::<(), stateright::temporal::Reason>(())
```

For ordinary models, pass estimated state and enabled transition counts to `CompactGraph::explore`. Zero lets the arrays grow. Overestimates may waste memory. A failed initial reservation returns `Reason::Memory`. Logical byte accounting uses the same full edge and state charges as the ordinary graph. The capacity hints do not limit exploration.

Each real transition occupies a pair of machine words (16 bytes on 64-bit targets) for the destination and original action index. Offsets delimit each row. Generic exploration additionally stores the enabled action values in order for exact reconstruction. Disabled actions leave gaps in indices. The slot in a trace counts enabled actions, including parallel edges. Terminal and TLC completion edges are implicit, counted in the statistics and appended last on expansion.

For a borrowed BFS table each row lists target IDs, in action order. Columns are the actions, so no action array is needed. Direct import reserves space from the row counts. It checks that every source has been discovered and accepts only previously seen targets or the next consecutive ID. Use generic exploration for different numbering, multiple roots or filtered actions. Import validates reachability within the supplied graph and cannot check completeness against an external protocol.

`ag_labels` computes the complement of backwards reachability from all bad states in linear time. Removing self-loops preserves that set. The transient reverse index is rebuilt per call. `invariant` returns the first bad state in BFS order with a shortest prefix. Neither method accepts fairness conditions.

For fairness, other formulas, certificates or model replay, convert with `into_graph()`. This consumes the compact graph and materializes full rows without re-running model callbacks. Budget for a temporary overlap of both representations. Apply fairness through the ordinary checker. Existing parallel, partial and disk exploration APIs are unchanged.

For reproducible measurements build with `cargo build --release --features temporal --example compact_bench`. Pass `standard`, `compact` or `import` and supply the vertex count followed by each row's Boolean safety bit, degree and target IDs on stdin, separated by whitespace. The benchmark assumes validated BFS input. It prints all AG labels and four rows of trial index, construction ns and AG ns. Parsing, validation and the subsequent invariant check are outside the timers.
