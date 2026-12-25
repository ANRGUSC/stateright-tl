# Measurements

24 December 2026, this branch on top of `7780293`, where `Graph::check` runs the [verified kernel](../../../docs/temporal/verified.md). The files name the parent commit because the merge was not committed yet. Two threads of an Intel Xeon at 2.3 GHz, 7 GB of memory, Linux 6.18, rustc 1.97.0 in release mode, Lean 4.36.0 compiled to native code. Five trials, three for the two large graphs. Reproduce with `compare.py --malachite CHECKOUT --bench`, which took 16 minutes.

* [summary.md](summary.md), [summary.json](summary.json): every phase, by backend, model and verdict, with spreads
* [results.csv](results.csv): every query of every trial
* [baseline.csv](baseline.csv): the first experiment, from [run 51516083849](https://github.com/ANRGUSC/stateright-tl/actions/runs/51516083849)

## Verdicts

| Queries | Paired | Verified | Violated | No fair run | Inconclusive | Absent | Disagreements |
|---|---:|---:|---:|---:|---:|---:|---:|
| the 162 of the first experiment | 162 | 54 | 108 | 0 | 0 | 0 | 0 |
| leader election, 6 formulas under 2 more assumptions, 2 variants | 24 | 14 | 10 | 0 | 0 | 0 | 0 |
| Malachite with relay, the same 27 formulas and 4 on termination | 31 | 18 | 13 | 0 | 0 | 0 | 0 |
| **all** | **217** | **86** | **131** | **0** | **0** | **0** | **0** |

All 162 verdicts and graph sizes equal the recorded ones. Each of the 262 counterexamples, 131 from each engine, was replayed on the model.

`malachite-small` and `malachite-large` are the configurations of the first experiment. The large one is `L-relay-none` with 694,774 states, where a fair run can miss a decision. `malachite-relay` is `L-relay-polka-only` with 653,672 states, where both engines verify that every fair run decides. Both counts equal [those of the integration](../../malachite/README.md).

## Large graphs

Seconds for all queries of a kind, each engine alone in its process, median of three trials.

| Graph | Queries | Rust | Lasso, checking | Lasso, total |
|---|---|---:|---:|---:|
| malachite-large | 6 verified | 2.0 | 12.1 | 12.1 |
| | 21 violated | 7.1 | 9.0 | 11.3 |
| malachite-relay | 18 verified | 7.0 | 49.8 | 51.9 |
| | 13 violated | 4.0 | 0.005 | 0.7 |

Verifying takes Lasso 6 to 7 times as long as Rust. For violations it depends on the query. Lasso explores the product as it goes and stops at the first violation, while Rust builds the product first. In both graphs Lasso's search was the faster one for 13 queries, usually by a wide margin, and that is all of them with relay. On the other 8 of `malachite-large` it had to look at most of the product, and these outweigh the rest.

An earlier version of this page compared Lasso with the search that the kernel replaced. That search took 5.1 and 29.2 seconds on `malachite-large`, so Lasso then looked better on violations than it does now.

## Cold and warm

Milliseconds per query, median. Cold is the first query of a session. It starts the worker and sends the graph. Overhead is everything except Lasso's own time.

| Graph | Rust, verified / violated | Lasso cold, overhead | Lasso warm, overhead | Lasso warm, total, verified / violated |
|---|---:|---:|---:|---:|
| leader1, 16 states | 0.02 / 0.02 | 36 | 0.2 | 0.5 / 0.3 |
| malachite-small, 10,136 states | 2.7 / 2.2 | 49 | 0.5 | 31 / 0.7 |
| malachite-large | 334 / 302 | 713 | 0.5 to 4 | 2,124 / 4.7 |
| malachite-relay | 369 / 296 | 607 | 0.7 to 4 | 2,566 / 4.8 |

Of the 713 ms on the large graph the worker takes about 514 to load it, evaluating predicates 105, encoding 39 and starting 40. Validating a counterexample takes about 4 ms, most of it to index the rows. With `Backend::Both` the times add up, since the engines run one after the other.

## Memory

| Graph | Rust process, Rust engine | Rust process, Lasso | Worker |
|---|---:|---:|---:|
| malachite-large | 1,117 MiB | 792 MiB | 141 MiB |
| malachite-relay | 1,038 MiB | 728 MiB | 224 MiB |

Peak resident memory. Both columns for the Rust process include exploration. The worker of the first experiment peaked at 364 MiB on the large graph.

## The default path

`Graph::check` is the one of the base branch except that `Graph::holds`, which it uses to confirm a counterexample, now evaluates shared subformulas once, keeping their values until their last use. The kernel and its adapter are unchanged.

## Limits seen elsewhere

* On a ring of n states with a violation whose cycle is the whole ring, Lasso took 0.4 s for 8,000 states, 1.6 s for 16,000 and 9.3 s for 32,000. This was measured on Lasso alone, without this bridge. The Rust search of that time took 27 ms for the last.
* The independent review found that parallel steps cost quadratic time and memory in an earlier version of the bridge: 14 s and 2 GB on a ring of 20,000 states with 50 self-loops each. That now takes 0.3 s and 157 MB if the query does not tell the loops apart, and 1.5 s and 243 MB if it does.
