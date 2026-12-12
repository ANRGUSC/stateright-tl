# Stateright temporal branch | engineering report

**11 December 2026 · Review candidate · Rust 1.90.0 · Linux x86-64**

The feature branch starts from stateright/stateright **ab8c8be9341505e0f71edbe5dd88ed275bd976a4** (0.31.0). The new opt-in checker executes the existing Rust Model transition interface. The tested fragment covers exact reachable finite graphs, universal propositional LTL including action predicates, weak and strong fairness, and mapped refinement obligations. This is an engineering implementation with conditional correctness arguments and empirical validation. There is no general equivalence theorem with TLC, independent certification, production-scale qualification or upstream acceptance.

## Start here

From the source checkout run the following commands.

```sh
cargo test --features temporal
cargo run --features temporal --example wireless
python3 validation/evidence.py
```

Use temporal::Graph::explore with Mode::Terminal or Mode::Tlc. Graph::properties reuses existing Property::eventually definitions. **Legacy spawn_bfs, spawn_dfs, on-demand search and simulation retain their original limitations.** Do not interpret an empty legacy discovery map as an exhaustive temporal result. The new graph constructor rejects truncation, including within_boundary cuts. A separate verify entry point returns a scoped report.

The branch contains docs/temporal/{audit,semantics,algorithms,guide,evidence}.md, validation/README.md, integration/esp/README.md, tests and raw result tables. The numbered stages below summarize the commit history.

## Milestones and decisions

| Phase | Implemented and exercised |
|---|---|
| 0 | Baseline 91 library tests. Reproduced missed cycles, order-dependent DAG join, boundary-induced terminal and depth-cut false success. Audited TLC, kla, Spot, tlx-live and open PRs #88–94. |
| 1 | Dense exact BFS, multiple roots, self-loops, parallel labels, stable IDs, terminal detection and explicit completion. Constant-hash test retained all 101 distinct states. |
| 2 | Filtered iterative DFS for F, invariant, reachability, deadlock and action safety queries. Original ping-pong actors rejected an unbounded boundary cut. Explicit finite variants explored 11 reliable and 4,094 lossy/duplicating states. |
| 3 | Nonempty edge lassos, Rust model replay, text, JSON and a local Explorer file import. Chromium smoke test displayed distinct prefix and repeat sections. |
| 4 | Overlapping weak and strong classes, explicit or derived enabledness, separate fair-path feasibility, independent witness validation. Uses guarded tlx-live 0.3.0 accepting-cycle search. |
| 5 | Negation-normal-form tableau, reachable product with generalized Büchi acceptance, independent lasso evaluator. Boolean operators, F/G, U/R/W, X, leads-to, finite quantification. |
| 6 | Supplied state and action maps, initial/observation/transition checks, pulled-back abstract formulas and fairness sufficiency. A stuttering implementation passed simulation but failed progress until service was assumed. |
| 7 | Verified, Violated, Witness, Unreachable and Inconclusive. A stopped graph build cannot produce a pass. Explicit no-fair-run diagnostic. |
| 8 | Deterministic parallel BFS batches, shared graph for multiple queries, measured CPU and memory tradeoffs. Serial remains preferable on the cheap synthetic transitions tested. |
| 9 | Actual TLC process comparisons, independent recurrent-subset and fixed-point oracles, seeded formula tests, automatic deletion shrinking. |
| 10 | Four production Rust handlers, a cyclic wireless example, nine named control-level protocol models, mutations and versioned evidence. |

## Validation ledger

| Run | Result |
|---|---|
| Default Cargo suite | 115 passed including documentation and three legacy behavior controls |
| Temporal Cargo suite | 130 passed including 92 library, 3 baseline, 12 temporal, 1 seeded-word and 22 documentation tests |
| Formatting, all-target all-feature Clippy, Rustdoc | Passed with warnings treated as errors for Clippy and Rustdoc |
| Six basic, six fairness and 2,048 seeded TLC cases | 2,060 agreements, 790 holds and 1,270 violations |
| Named TLC cases | 28 agreements, 14 holds and 14 violations. Includes nine control-model protocol scenarios. |
| Mutation TLC comparisons | 45 control-model and 3 production-slice agreements |
| Fairness feasibility diagnostic | TLC established the impossible goal vacuously. Rust explicitly returned NoFairBehavior. Kept separate from the 2,136 ordinary comparisons. |
| Recurrent-subset reference | 6,912 exhaustive two-state instances and 10,000 seeded cases agreed |
| Simple eventuality reference | All 28,672 three-state graph, root-set and target combinations agreed with a least fixed point |
| Deterministic infinite words | 2,000 seeded nested formulas agreed with fixed-point lasso evaluation |
| Serialized wireless evidence | Both witnesses closed and refuted the conjunction. Each broke exactly the removed assumption. |

No unexplained verdict disagreement remains in the executed cases. These counts overlap by design. TLC 2.19 (v1.7.4, rev 5a47802) ran as a separate JVM for each comparison. Two harness issues were resolved before counting results. TLC rejected an empty enumerated Next, so the translation explicitly includes its permitted silent step. TLC sometimes names the inner predicate P when checking an invariant, so the parser accepts that diagnostic and rejects unrecognized output. The source audit separately used tlaplus/tlaplus 308bdb6df1b3f4e3cea97d274c9624d41c70d884. Seeded TLC tests select twelve formula templates. Arbitrary nesting and X were exercised separately. Resource cutoffs are negative Rust controls, not attempts to equate the two runtimes' limits. CI configuration was updated, but no hosted CI run is claimed.

## Protocol results

External source ANRGUSC/espnow-protocols-rust f54dda2aa9d5f9e83ceffd600c61083a43621aaf. The adapter reconstructs private local state by deterministic replay of actual timed event handlers. All nine environments passed their selected safety checks. Each reliable case fails progress if the scheduler can silently stutter forever. With weak service fairness the following results were obtained.

| Protocol and property | Drop budgets in order | Reachable states | Progress in order |
|---|---|---|---|
| CoAP completion and one effect | 0, 1, 10 | 4, 14, 218 | holds, holds, violated |
| Two-phase commit, all nodes decide | 0, 1 | 528, 1,416 | holds, violated |
| Election, all report the best candidate | 0, 1 | 41, 316 | holds, violated |
| AODV, stable A→B→C route | 0, 1 | 8, 17 | holds, violated |

Loss budgets are maxima, not thresholds for minimal failure. The models use one transaction or discovery, fixed participants, fixed frame delays, all equal-time orderings, authentic packets and no resets. A single lost notification may leave a participant blocked. The negative results are admissible behaviors under those assumptions, not necessarily implementation bugs. The separate wireless model supports indefinite retry and changing connectivity with a fixed winning identity. The production adapter does not model arbitrary topology churn, a full physical MAC, or deployment timing.

Of 12 algorithm-level mutants, legacy safety detected 3, terminal-mode FG(done) detected 9, and fair FG(done) detected 8. Their union detected 12. Weak service fairness excludes the Skip-only starvation behavior. Early acknowledgment, wrong destination and duplicate effects can all coexist with eventual completion, explaining the need for safety checks. A separate temporary production mutation removed one decision notification. All eight vote assignments were checked in Rust. Agreement passed and both progress checks failed. TLC reproduced all three results for the unanimous-yes slice. The mutation translations consume the affected graph and cannot independently validate Rust extraction. See validation/mutations.csv.

## Performance

Five fresh release processes per configuration and size, medians on this host. Each state has two cheap outgoing transitions. The 100,000-state measurements below use the rerun after the concurrent TLC campaign finished. Earlier contended observations are retained separately. Memory is process high-water RSS in MiB.

| Configuration | 10k total ms | 100k total ms | 100k peak MiB |
|---|---:|---:|---:|
| Clean upstream safety BFS | 3.31 | 35.88 | 21.8 |
| Branch safety, feature off | 3.02 | 34.30 | 21.8 |
| Branch safety, feature on | 2.97 | 33.71 | 22.1 |
| Exact graph plus F | 3.13 | 32.92 | 25.6 |
| Four-worker graph plus F | 4.99 | 39.10 | 27.1 |
| Exact graph plus fair F | 6.07 | 130.11 | 45.1 |
| Exact graph plus general GF | 15.46 | 304.29 | 78.2 |

There was no clear safety-only slowdown in this sample. The small differences do not establish a speedup. The 100k serial build median in the simple F configuration was 27.25 ms. Only the three safety rows compare identical checks. These small integer-state workloads do not establish performance on memory-heavy protocol models. See validation/bench.csv, validation/contended.csv and validation/bench.py.

## Capability comparison and remaining work

| Capability | Branch | TLC relationship or gap |
|---|---|---|
| Reachability and safety | Exact Eq/Hash graph, real-edge safety, allowed terminals | TLC uses state fingerprints and separate deadlock checks. |
| Infinite behavior | Terminal-only completion or silent loops everywhere | Match the TLA+ variable tuple, auxiliary labels, fairness and stutter policy explicitly. |
| Temporal properties | Propositional LTL over source/step, weak and strong fairness | No TLA+ expression interpreter. U/R/W use history encodings in comparisons. X observes stutters. |
| Diagnostics | Replayable lassos and separate feasibility result | No shortest guarantee. Explorer imports trace files, without interactive temporal search. |
| Refinement | Forward simulation and checking mapped temporal obligations | No general trace inclusion, history/prophecy synthesis or temporal quantification. |
| Resources | Logical graph budget, state/edge/depth caps, product caps, cooperative cancellation and deadlines | No hard heap bound, disk graph, checkpoint recovery, incremental graph repair or parallel SCC search. Incomplete graphs conservatively withhold even early failures. |
| Reductions and scale | Full exact graph, lazy reachable product, parallel transition generation | No temporal symmetry or partial-order reduction. Product growth can be exponential. Depth above 256 may be unsupported, with 32-bit backend IDs. |
| Certification | Versioned finite data, independent witness reader and optional F rank | No Lean proof, validated automaton export, certified SCC decomposition or production conformance theorem. |

## Contribution sequence

1. Coordinate with the authors of open #88–94 before changing the public Property or Path types. Offer the minimized regressions and common semantic tests first. Keep the legacy limitations explicit.
2. Propose the opt-in exact graph, typed outcomes, filtered DFS and replay as one independently useful series. Review action ordering, legacy boundaries and model contracts with actor users.
3. Review tlx-live pin, license, ID limits, memory accounting and witness acceptance against the differential harness. Submit fairness, then the compositional translator, then refinement and evidence in separate review units.
4. Keep the external protocol adapter optional. Before recommending production use, run independent code review and wider hostile-formula tests, add allocation controls and product-size telemetry, test large real workloads, then benchmark CSR or disk-backed storage. Any reduction needs its own preservation argument. Hosted CI and upstream merge remain external follow-up.

The immediate open questions are the long-term upstream API, hard resource enforcement and independent certification of graph construction and acceptance. No remote branch, release, issue or pull request was published.
