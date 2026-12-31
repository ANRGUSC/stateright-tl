# What survives a matched invariant optimization?

This research branch starts from [the SRTL revision used by Sanguine](https://github.com/ANRGUSC/stateright-tl/commit/4795efe1ca94afbdf5d173bcadcd386b3ed30c96). It leaves Graph::check unchanged. Graph::check_research recognizes only a fairness-free G of one state atom. On a closed, total, reachable graph every state lies on an infinite execution from a root. Thus a failing state suffices, and if no reachable state fails the formula holds. A finite graph guarantees that repeatedly following the first outgoing edge eventually closes a cycle. The ordinary semantic check validates the resulting lasso. With fairness, the failing prefix might admit no fair continuation. Fair queries, step predicates and all other formula shapes go to the original checker.

The new path bypasses product limits and is outside the scope of the existing kernel proof. It still polls graph limits. The differential test enumerates every two-state directed edge relation and Boolean labeling with root zero in both terminal and TLC modes. It checks replay and also exercises delegation for fairness, step predicates and eventuality.

## Method

Run [the workflow](../../.github/workflows/research-g.yml) on the research branch. The checkout pins [Sanguine](https://github.com/ANRGUSC/sanguine-tl/tree/48e81308057cf8c661b43ab9080ce23649e1362f) and [upstream](https://github.com/stateright/stateright/tree/86fbdeff72dcbfe71abc96a272f03991cbc2af30). It uses the Sanguine field driver and each protocol's original exporter. All four engines receive identical state IDs, adjacency lists and safety bits. The Python oracle checks all AG labels by backward reachability. Rust replays temporal counterexamples and checks upstream paths against the input. For the exact inputs and trial results see the workflow artifact (graph hashes, raw measurements and Cargo locks).

Two blocks per graph run the engines in forward and reverse order, each with a fresh process, one warmup and three recorded trials. Reported medians use all six samples. The combined time is the median of per-trial sums for graph construction, CTL AG and LTL G. Only the G algorithm differs between the two SRTL modes. The direct upstream column covers a single default BFS with Property::always on the same table, including its own exploration. It can finish early and does not compute all AG labels or retain a graph for the next query.

Times exclude protocol export, loading the input table, formula setup, external validation and teardown. They include internal evidence checks. These are bounded protocol examples on one hosted runner. They do not measure full native protocol execution, general LTL, symbolic performance or unbounded safety. The Raft depth-8 violation concerns the example's crash/recovery behavior. It is not a finding about Raft itself.

## Results

[Passing run](https://github.com/ANRGUSC/stateright-tl/actions/runs/53003689548) at ce32f9a354a96100f6898f63d79995ed1a9dfa85. Times in milliseconds, with [raw samples](samples.json). Upstream is a separate workload.

| Graph | Stock G | Scan G | Stock total | Scan total | Sanguine total | Total speedup in SRTL | Upstream BFS | BFS states |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| raft-n3-normal-d7 | 23.2416 | 0.1894 | 39.6542 | 15.1728 | 4.5732 | 2.61× | 18.730 | 73408 |
| raft-n3-normal-d8 | 85.2537 | 0.5409 | 152.2126 | 62.9377 | 20.9777 | 2.42× | 81.063 | 277096 |
| mal-v0-a3-d10-fault | 1.7944 | 0.0066 | 3.4139 | 1.4807 | 0.3489 | 2.31× | 0.424 | 2618 |
| mal-v0-a3-d10 | 1.7706 | 0.0278 | 3.3624 | 1.4884 | 0.3559 | 2.26× | 1.736 | 10733 |

The shortcut transfers. SRTL accelerates by 2.26–2.61× for the combined workload. Sanguine retains a 3.0–4.25× advantage on that workload. Graph construction and AG dominate both optimized totals. Upstream discovers just 2,618 states on the injected Malachite fault and beats optimized SRTL there. The difference in required outputs matters. No inference about language speed follows from these timings.
