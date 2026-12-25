# Stateright temporal branch | engineering report

## Verified serial checker

`Graph::check` now runs a kernel that is translated to Lean by Charon and Aeneas and proved sound and total for every finite graph, LTL formula and list of fairness classes. [The guide](docs/temporal/verified.md) lists theorems, coverage and trust, and [the ledger](verification/README.md) lists revisions, results and open work. Statements below about `tlx-live` apply to serial checks only at the revisions they name. It still serves `check_parallel` with several workers and `product_evidence`.

## A second LTL engine

The optional feature `temporal-lasso` lets [Lasso](https://github.com/verse-lab/Lasso), written and verified in Lean, decide the queries of `Graph::check`, alone or together with the verified Rust kernel. The two share no code and no proofs, so its main use is an independent cross-check. See the [guide](docs/temporal/lasso.md), the [design and tests](integration/lasso-worker/README.md) and the [measurements](integration/lasso-worker/results/README.md). Both engines agreed on 217 queries of real models, including all 162 of the first experiment and Malachite with 694,774 states, on the cases that the subset oracle also decided, and on generated queries with nested operators, parallel steps and mixed fairness. Proved in Lean: the answer is right for the graph and predicate values the worker has decoded. Tested only: encoding, decoding and everything before them. Known limits: x86-64 Linux, no counterpart to product and memory limits, quadratic time for runs with very long cycles.

## Upstream sync through 5cea78f

Upstream moved properties and fairness from `Model` into `Specification`, and checks now borrow the model. `Graph::properties` takes the same `Specification`. The verified kernel, its adapter and its proofs are unchanged. The baselines in `integration/ring` and `integration/malachite` keep the old interface, since they build against pinned earlier revisions.

* All 28,672 three-state cases again agree with the independent fixed point in BFS, DFS and the exact graph API.
* `tests/upstream.rs` compares `always_reachable`, `eventually` and `leads_to` in BFS, DFS and the exact graph on 5,000 random models, with weak and strong fairness. They agree.
* The handler and ring integrations pass against their pinned protocol sources.

## Partly explored models

`Partial::explore` keeps what was explored when a limit or the boundary cuts something off, and looks for violations there. It is a separate type whose checks can not return `Verified`. [The guide](docs/temporal/partial.md) says why its findings hold for the whole model, and what it misses. `Graph` and the kernel are unchanged.

## Violations in groups

Five functions on `Graph` report more than the first violation, grouped by a rule of the caller. For invariants, steps and deadlocks the list is complete. For LTL `sample_violations` is an overview that can miss groups, and `all_violations` goes on with the verified checker until no violation is outside the groups found. [The guide](docs/temporal/violations.md) has the semantics, costs and tests. `Graph::check` and the kernel are unchanged. The parallel search was split into functions for this, with the same results.

## Upstream sync through 82a0b94

The default branch `temporal` incorporates upstream fairness, leads-to and always-reachable checks. The `temporal-rebased` branch now mirrors it. Earlier measurements below refer to the indicated commits.

## Rebase on upstream 6db37d6

The initial rebase incorporated 14 upstream commits after ab8c8be. The merge preserved the previous history through 0dd29ef, including the Malachite integration. The following checks were run on the rebased snapshot, preserved at 045dbc2. Upstream now handles cycles and converging paths for basic eventuality. The original evaluation below uses its own pinned revisions.

* All 28,672 three-state cases agreed with the independent fixed point in BFS, DFS and the exact graph API. Each detected 15,440 violations with no false alarms. Run `sh technical-report/maintainers/compare.sh . bfs`, then repeat with `dfs` and `graph`.
* Rust 1.85 passed the default suite and examples. Rust 1.90 and 1.100.1 passed the all-feature suite (153 tests plus six example tests each). The optional tlx-base dependency needs a newer compiler than 1.85.
* The CI-sized TLC comparisons, independent oracle, guard tests and Lean 4.19 certificate checks passed locally. These are regression checks on the new branch. The larger measurement campaigns below retain their original revisions.
* Three Malachite adapter tests passed. The weak-quorum test process received SIGKILL during full graph construction. In a separate diagnostic run with the same parameters, stopping the negative control at the first disagreement gave a replayable six-step path. The normal-quorum control verified agreement over 5,019,309 states. The original integration tests are unchanged.

## Original evaluation

**11 December 2026 · Review candidate · Rust 1.90.0 · Linux x86-64**

The feature branch starts from stateright/stateright **ab8c8be9341505e0f71edbe5dd88ed275bd976a4** (0.31.0). The new opt-in checker executes the existing Rust Model transition interface. The tested fragment covers exact reachable finite graphs, universal propositional LTL including action predicates, weak and strong fairness, and mapped refinement obligations. This is an engineering implementation with conditional correctness arguments and empirical validation. The Lean pilot below covers specific finite obligations. General TLC equivalence, production qualification and upstream acceptance remain open.

## WP1–WP3 update

[Technical report, second edition](technical-report/stateright-tl-second-edition.pdf) · [LaTeX](technical-report/stateright-tl-second-edition.tex) · [Evaluated code](https://github.com/ANRGUSC/stateright-tl/tree/608276d91539749f53c6d44307a69eaa96807ebf)

| Package | Implemented and exercised | Still open |
|---|---|---|
| [WP1 · Scale](docs/temporal/scale.md) | Audited SQLite checkpoints, disk fair LTL products, parallel SCC and component-level acceptance, dense regeneration, Linux address-space guard, interrupted writes and recovery | Live delegated cgroup validation, giant-component parallelism, restart within temporal queries, sustained real workload testing |
| [WP2 · Validation](validation/README.md#branching-campaign-and-independent-backends) | 1M subset oracle comparisons, 110k deterministic comparisons, 100k branching inputs, negative controls and mutations | Independent replication, broader randomized branching formulas, further deployments and independent code review |
| [WP3 · Certification](certification/README.md) | Lean commit model, supplied generalized Büchi product, direct graph proofs of nonvacuous delivery and stabilization with Streett pairs, seven negative controls | Rust correspondence, extraction, surface formula and atom fidelity, scalability of kernel computation |

### Validation after the work packages

The default suite passed 115 tests. All features passed 143. Formatting, Clippy and Rustdoc passed. The five [hosted checks](https://github.com/ANRGUSC/stateright-tl/actions/runs/48943103621) passed at the evaluated code revision. The optional handler integration and its separate omission mutation were rerun. The old milestone counts below remain as the initial baseline.

* The separate disk and parallel fair backends each agreed with the serial and subset results on 6,912 exhaustive and 10,000 seeded inputs. The million-state disk fair stabilization query finished in 155.290 s. Dense simple eventuality with 100M states and 200M edges took 4.636 s. Both synthetic runs used a 96 MiB virtual address limit. Three injected file-size failures yielded Inconclusive, then recovery succeeded.
* All 100k branching cases agreed with the independent subset oracle. TLC covered 15,304 positives by full search and 84,696 negatives by validating the proposed fair violating word. These were 197 batches. The counts describe inputs, not separate processes.
* Lean checked both conjuncts separately for the 20-state wireless graph under five fairness assumptions. Each has an existence proof and a universal proof. A combined 222-vertex certificate attempt was killed. Kernel evaluation remains a bottleneck.
* Experimental [fair trace inclusion](docs/temporal/inclusion.md) compares finite nondeterministic systems with one letter per completed step. Tests cover 256 visible pairs of two-state graphs and selected hidden-choice and fairness cases. No asynchronous hiding or general temporal quantification is claimed.
* Disk and serial answers agreed on 384 two-state cases, including stutter alternatives. SCC labels matched transitive closure on 512 three-state graphs at four worker counts. Parallel eventuality agreed with DFS on 4,096 graph/goal combinations. Returned lassos replayed.
* A million-state tree with two million edges used 15.2 MiB peak RSS on disk versus 256.8 MiB in memory, taking 14.038 s versus 0.589 s. These are single release observations. The 10M recovery test killed exploration after a committed batch and completed 20M edges on restart under a 96 MiB address-space limit. The repeat run resumed at state 12,288, spent 203.632 s in the resumed process and used 15,492 KiB peak child RSS and 849,739,776 database bytes. This exercises simple eventuality on a synthetic workload.
* Two seeded runs reproduced 384,620 holds and 615,380 violations against the independent subset oracle. Two batched TLC campaigns reproduced 57,347 holds and 52,653 violations. All comparisons agreed. These deterministic paths have one fair behavior modulo stuttering. They extend the earlier individual TLC runs but cannot replace branching cases.
* All eight checker mutants were caught. For the 96 new commit model mutants the union of properties detected 80. The other 16 remove an ordering choice while allowing completion. All 291 Rust/TLC checks, including the clean control, agreed. See [raw results](validation/commit.csv).
* Lean checked agreement in the 28-state reliable and 44-state lossy two-participant model. The reliable model has a fair run and all fair runs decide. The lossy model admits a fair infinite execution with an undecided node. A separate theorem rules out an accepting path on the supplied 56-node weakly fair product. Neither theorem certifies the Rust compiler, production handlers or the entire checker.

**Current review priorities** are the restart trust contract, fairness semantics of exported products and independent replication. No unexplained verdict mismatch was observed in these runs. The fork is a research candidate and has no production qualification.

## Start here

From the source checkout run the following commands.

```sh
cargo test --features temporal
cargo run --features temporal --example wireless
python3 validation/evidence.py
```

Use temporal::Graph::explore with Mode::Terminal or Mode::Tlc. Graph::properties takes the Specification that the ordinary checkers use. **BfsChecker, DfsChecker, Simulator and Explorer retain their original limitations.** Read Report::verdict, and do not interpret an empty discovery map as an exhaustive temporal result. The new graph constructor rejects truncation, including within_boundary cuts. A separate verify entry point returns a scoped report.

The branch contains docs/temporal/{audit,semantics,algorithms,guide,evidence}.md, validation/README.md, integration/handlers/README.md, tests and raw result tables. The numbered stages below summarize the commit history.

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

No unexplained verdict disagreement remains in the executed cases. These counts overlap by design. TLC 2.19 (v1.7.4, rev 5a47802) ran as a separate JVM for each comparison. Two harness issues were resolved before counting results. TLC rejected an empty enumerated Next, so the translation explicitly includes its permitted silent step. TLC sometimes names the inner predicate P when checking an invariant, so the parser accepts that diagnostic and rejects unrecognized output. The source audit separately used tlaplus/tlaplus 308bdb6df1b3f4e3cea97d274c9624d41c70d884. Seeded TLC tests select twelve formula templates. Arbitrary nesting and X were exercised separately. Resource cutoffs are negative Rust controls, not attempts to equate the two runtimes' limits. See the newer hosted run above.

## Protocol results

The [optional handler adapter](integration/handlers/README.md) pins the external source revision. It reconstructs private local state by deterministic replay of actual timed event handlers. All nine environments passed their selected safety checks. Each reliable case fails progress if the scheduler can silently stutter forever. With weak service fairness the following results were obtained.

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
| Refinement | Forward simulation, mapped temporal obligations, experimental synchronous trace inclusion | No asynchronous hiding, history/prophecy synthesis or temporal quantification. |
| Resources | Logical graph budget, state/edge/depth caps, product caps, cooperative cancellation and deadlines | Optional disk search and address-space guard are described above. No incremental graph repair. Incomplete graphs conservatively withhold even early failures. |
| Reductions and scale | Full exact graph, lazy reachable product, parallel transition generation | No temporal symmetry or partial-order reduction. Product growth can be exponential. Depth above 256 may be unsupported, with 32-bit backend IDs. |
| Certification | Versioned finite data, independent witness reader and optional F rank | Lean checks finite models, supplied Büchi products and core formulas on supplied marked graphs. No production conformance theorem. |

## Upstream coordination and review

The first contact should be a single comment on [the existing liveness discussion](https://github.com/stateright/stateright/pull/88) linking the report, fork and reproducible examples. Acknowledge ZeroDayTea’s work on cycles, loop reporting, fairness and leads-to. Ask which shared semantics, tests or APIs would help. Avoid parallel proposals while the maintainers are considering related work.

If invited, start with the agreed regressions, then offer separately reviewable graph and replay, acceptance, formula and refinement changes. Preserve safety-only defaults. Review the dependency pin, model contract, limits and replay order with maintainers. Disk, parallel and Lean work can evolve independently of the core API.

Current priorities are external replication, reviewing the trust boundary of restart and export, and model-to-code correspondence. Open design questions include upstream API ownership, treatment of simultaneous fairness assumptions in reduced graphs and how to validate long proofs without unbounded kernel work. No temporal reductions are enabled. Upstream acceptance and production qualification remain open.
