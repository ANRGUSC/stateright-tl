# Property-aware LTL planning experiment

Opt-in APIs are Graph::check_planned in SRTL and sanguine.ltl_planned in Sanguine. The default paths remain available for comparison. The planner works on complete graphs. Backend selection for compact symbolic transition descriptions is separate.

| Universal query without fairness | Plan |
|---|---|
| Local Boolean predicate p | Evaluate at every initial state |
| G p | Scan reachable states |
| ¬F p | Scan reachable states with the predicate inverted |
| Any of the above using step predicates | Inspect each outgoing step at the selected states, including legal stutters |
| Other temporal structure or any fairness | Delegate to existing LTL checker |

Local predicates may combine constants, state or step atoms, negation, conjunction and disjunction. SRTL limits classification to 128 expanded nodes and delegates beyond that. Sanguine conservatively delegates if a temporal node precedes the local body in the postorder table. It retains its existing single-atom G shortcut. SRTL recognizes G and F by their false-release and true-until encodings.

A root or reachable bad transition has a finite prefix from a root, and totality lets us extend that prefix to an infinite execution. In the finite graph one successor choice per state eventually closes a cycle. The witness includes the failing edge when relevant. Strong or weak fairness can exclude the extension, so neither specialization attempts fair queries. Sanguine's added stutters have false step atoms. SRTL passes None as the action on silent steps.

## Measurement design

Each engine compares its own ordinary LTL checker (stock) with its planner on one prebuilt graph. Each query uses two warmup pairs and six measured pairs. Order alternates within pairs. Ratios divide the stock median by the planned median. Measurements exclude export, graph construction, formula and label preparation, printing and external replay. The SRTL path includes its internal semantic confirmation. The Sanguine path consumes precomputed truth tables. Cross-language query ratios would confound these representation costs.

The inputs are four bounded graphs from two example protocols. We split safe into even and odd state-ID obligations so their conjunction is equivalent to safe. The forbidden predicate is the complement of safe. These are controlled rewrites of one property, not independent protocol claims. The transition query forbids real self-loops and permits added stutters. The initial predicate and F safe both hold at the root on these inputs. F safe exercises unoptimized fallback. Tiny initial checks are timer-sensitive. This is a single hosted-runner experiment with no claim about unbounded production workloads, peak memory or general liveness speedups.

## Evidence

[Paired CI](https://github.com/ANRGUSC/stateright-tl/actions/runs/53004362548) tested [SRTL](https://github.com/ANRGUSC/stateright-tl/tree/e6d83b64e4f4c5cafd7e2cd5a46ccf127bbbfcdf/research/g-safety) against [Sanguine](https://github.com/ANRGUSC/sanguine-tl/tree/ced913ff6a0fbd844872f4550c447b6471599107). The runner reported Intel Xeon 6973P-C. See [raw nanosecond samples](query-samples.json) for all pairs. SRTL compared against the original checker on 16 two-state relations × 4 labelings × 2 completion modes × 8 formulas, both with and without a weak fairness class. [Sanguine validation](https://github.com/ANRGUSC/sanguine-tl/actions/runs/53004459856) passed 29 tests and an additional exhaustive check over 36 reachable labeled one- and two-state simple tables. That follow-up added witness predicate checks to the benchmark outside timing. The planner itself is unchanged.

Median query times in microseconds. Each cell gives stock → planned (speedup). Very small timings can be dominated by clock and call overhead. See the [separate graph-build and upstream comparison](https://github.com/ANRGUSC/stateright-tl/tree/research/g-safety/research/g-safety) for complete workload costs.

| Table and checker | G safe | G (p ∧ q) | ¬F bad | No real self-loop | Initial | F safe |
|---|---:|---:|---:|---:|---:|---:|
| raft-n3-normal-d7 srtl | 25625.4 → 218.4 (117.35×) | 28534.7 → 732.8 (38.94×) | 26729.6 → 390.3 (68.49×) | 25286.5 → 165.5 (152.81×) | 6264.0 → 0.271 (23114.54×) | 7769.1 → 7819.1 (0.99×) |
| raft-n3-normal-d7 sanguine | 17.6 → 17.6 (1.00×) | 17024.0 → 682.3 (24.95×) | 15727.2 → 498.3 (31.56×) | 14153.5 → 296.8 (47.69×) | 995.0 → 0.248 (4004.14×) | 996.9 → 985.7 (1.01×) |
| raft-n3-normal-d8 srtl | 89623.8 → 541.7 (165.43×) | 99155.8 → 1420.5 (69.80×) | 94303.2 → 791.8 (119.10×) | 102245.0 → 246.2 (415.32×) | 25934.8 → 0.387 (67101.80×) | 32004.0 → 31653.1 (1.01×) |
| raft-n3-normal-d8 sanguine | 40.3 → 40.3 (1.00×) | 77855.0 → 1554.2 (50.09×) | 61745.7 → 1133.0 (54.50×) | 58554.5 → 297.9 (196.52×) | 3031.6 → 0.209 (14470.47×) | 3019.3 → 3005.8 (1.00×) |
| mal-v0-a3-d10-fault srtl | 1723.9 → 5.559 (310.11×) | 1856.3 → 13.5 (137.13×) | 1769.6 → 7.965 (222.17×) | 1812.3 → 110.2 (16.44×) | 470.1 → 0.164 (2866.40×) | 557.3 → 563.2 (0.99×) |
| mal-v0-a3-d10-fault sanguine | 0.609 → 0.622 (0.98×) | 853.4 → 17.2 (49.56×) | 747.9 → 12.8 (58.46×) | 852.7 → 171.8 (4.96×) | 56.8 → 0.171 (332.29×) | 56.1 → 56.0 (1.00×) |
| mal-v0-a3-d10 srtl | 1736.7 → 28.3 (61.40×) | 1901.2 → 93.4 (20.35×) | 1792.8 → 48.8 (36.73×) | 1873.4 → 108.3 (17.30×) | 470.3 → 0.185 (2535.51×) | 575.3 → 570.6 (1.01×) |
| mal-v0-a3-d10 sanguine | 2.651 → 2.615 (1.01×) | 918.2 → 98.8 (9.29×) | 815.0 → 72.4 (11.26×) | 844.7 → 166.3 (5.08×) | 50.9 → 0.104 (486.66×) | 50.9 → 50.9 (1.00×) |

## Interpretation and recommendation

* Keep the planner as an opt-in experiment in SRTL. Its verified kernel does not cover the new paths. Before switching defaults, prove the classification and witness reduction, document which budgets apply, and test concurrent, multi-root and resource-limited executions. Existing product limits do not cap a scan.
* Sanguine is a candidate for opt-in inclusion after review. Keep the direct atom path. Boolean evaluation still interprets the formula per state. At Raft depth 8 the conjunction took 1.554 ms versus 0.040 ms for the precomputed atom. Consider compiling Boolean predicates or combining cached bitsets for repeated checks. Account for label generation before committing to either design.
* For both, the strongest edge wins involve early counterexamples on Raft. On Malachite the whole edge set is scanned, with smaller gains. Fallback ratios near one do not establish an overhead bound for arbitrary formulas. Initial checks touch one root here. Their large ratios do not include finding or building that root.
* Before enabling either by default, test held-out protocols and deeper shared formula DAGs, measure peak memory and whole-session costs, and expose which plan ran. None of these measurements establishes symbolic solver acceleration.
