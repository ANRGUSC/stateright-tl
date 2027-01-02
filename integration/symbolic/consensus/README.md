# Full-model bounded safety on exported transitions

**Use native exploration for these models.** Manyan and Z3 can cross-check bounded reachability on the exported graph, but the native exporter has already done the expensive work. Retain symbolic-first dispatch for compact transition formulas where the solver can avoid enumerating states.

## What ran

* [Malachite](malachite/README.md) uses three pinned native drivers, one Byzantine validator, and the repository’s bounded adversary and turn scheduler. Twelve exports vary the faulty validator, allowed adversary messages, depth and an injected missing-lock defect. Depth 24 reaches the next round.
* [Raft](raft/README.md) uses the complete actor model from the repository example. Seven exports cover two and three nodes, elections, broadcasts, message delivery and replication. Both six-step clean cases reach a commit. The fault promotes candidates before they have a majority.

The properties here are bounded state safety. There is no fairness or liveness proof. Full refers to the existing executable models under these configurations. Neither production cluster deployment nor exhaustive checking of all protocol configurations is implied.

## Interpretation

The native exporter starts with all in-bound initial states, visits each distinct model state using the native hash and equality implementation, and retains all enabled in-bound transitions to the requested depth. A cap stops the export with an error. It labels bad states using the native predicates and checks a shortest violating path again through native actions. Export only to fresh paths. The snapshots must come from a trusted producer. Structural validation cannot prove that a producer included every enabled action.

The CLI parses the graph and checks coverage of every layer before the horizon. The symbolic encodings choose an initial state, then use the graph relation and stuttering to express reachability in at most k steps. Stuttering preserves this safety question. Z3 receives QF_BV and Manyan receives a guarded TLA+ integer transition. With no bad labels the target is an ID outside the graph. Such queries are easy in principle and cannot independently validate the property labels. Fault graphs and queries just short of their shortest witness test nontrivial reachability. Every solver witness is checked against graph edges, initial states, endpoint and length. Its exact path may differ from the native replay.

Automatic selection is deliberately deterministic on materialized input. It takes BFS for every graph, irrespective of the labels. The existing expression-based selector still applies to compact transition models. To reduce exploration costs on these protocols, a future backend would need a faithful symbolic representation of transitions before enumeration. A faster graph solver alone cannot provide that benefit.

## Reproduce

From integration/symbolic on Linux with both solver variables set as in the [parent guide](../README.md), use a fresh graph directory. The model build scripts need Python, curl and Rust. Raft's script changes working directory, so pass an absolute destination.

```bash
D=$(mktemp -d)
cargo build --release --locked --bin consensus
bash consensus/raft/run.sh "$D"
python3 consensus/malachite/exports.py "$D"
python3 consensus/smoke.py "$D"
target/release/consensus auto "$D/raft-n3-d6.json"
target/release/consensus manyan "$D/mal-v3-a1-d8.json" 5000
target/release/consensus z3 "$D/raft-n3-d3-fault.json" 5000 1
python3 consensus/measure.py "$D" > consensus/trials.csv
python3 consensus/summary.py > consensus/results.csv
```

The last two commands replace local results. CLI arguments are engine, snapshot, optional solver budget in milliseconds and optional shorter horizon. Exit codes 0, 1 and 2 mean safe through the bound, replayed graph violation and inconclusive or error, respectively.

## Measurement design

Three fresh processes per engine and query with shuffled order, a 5-second solver budget and a 2 GiB per-process address-space cap. [Trials](trials.csv) report native exploration once per export, separate parse and check times, wall time including CLI startup, witness IDs and errors. Native time includes graph construction and labeling through the bound, excluding serialization and replay. Check time includes encoding, solver startup and graph replay where applicable, excluding graph loading. End-to-end use must also pay for native exploration, serialization and loading. [Summary](results.csv) gives medians in milliseconds only where all three runs completed. A blank median is censored, never a pass. This is a single-host experiment and process startup can obscure small timing differences.

### Selected clean configurations

| Model | States | Edges | Native export ms | Auto check ms | Manyan ms | Z3 ms |
|---|---:|---:|---:|---:|---:|---:|
| Malachite v3, one adversary message, depth 8 | 76 | 102 | 0.57 | 0.0035 | 64.94 | 51.48 |
| Malachite v3, two messages, depth 8 | 353 | 572 | 2.99 | 0.0126 | 419.84 | 150.61 |
| Malachite v0, three messages, depth 10 | 10,733 | 16,198 | 72.93 | 0.3234 | timeout | 1,290.64 |
| Raft, two nodes, depth 6 | 460 | 1,084 | 2.60 | 0.0188 | 480.50 | 105.80 |
| Raft, three nodes, depth 5 | 5,332 | 14,469 | 58.34 | 0.2023 | timeout | 2,424.18 |
| Raft, three nodes, depth 6 | 19,699 | 55,344 | 325.73 | 0.7892 | timeout | 859.24 |

Z3 finished the largest clean Raft query faster than the preceding size. A single solver run is not a monotone function of graph size. Formula structure, horizon and the designated targets all matter. On the 10,733-state Malachite graph, Z3 completed the clean query but timed out on all three attempts to find a witness for the injected fault. The native exporter had already found a five-action violation. A timeout is never evidence of safety.

### Completion and interpretation

The 19 native exports yielded 25 queries, including six extra bounds immediately before a known violation. Each was repeated three times for each of four requests, for 300 runs. The two depth-24 exports and their prefix query were measured in a separate batch with the same settings.

| Request | Completed | Violations replayed on graph | Timeouts |
|---|---:|---:|---:|
| Auto (BFS) | 75/75 | 21 | 0 |
| Explicit BFS | 75/75 | 21 | 0 |
| Manyan | 52/75 | 15 | 23 |
| Z3 | 66/75 | 15 | 9 |

All 268 completed verdicts agreed with native exploration. The 32 timeouts remained unknown. Repeated trials are not independent protocol cases. Neither solver exposed a new protocol defect. The shorter bounds on faulty graphs also show why the choice of horizon matters. A missing lock first appeared at step 18 in the two-round run, but neither solver completed its checks on that mutant at depth 17 or 24 within the budget.
