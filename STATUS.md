# Temporal branch | work log

1. Baseline ab8c8be9341505e0f71edbe5dd88ed275bd976a4. Rust 1.90.0. 91 library tests and 3 baseline reproducers passed. Upstream has open overlapping PRs. See docs/temporal.
2. Next work in order: exact exploration, eventuality, witnesses, fairness, LTL, refinement, result review, measurements, TLC campaign, protocols and evidence. Main risks are inconsistent models, product growth and semantic drift between tools.
Phase 1. Retain exact reachable multigraph and enforce exploration limits. Graph tests passed.
Phase 2. Check legacy properties with filtered DFS and exact safety predicates. Join and cycle tests passed.
Phase 3. Replay and export finite and infinite traces. Add Explorer JSON import. Tamper tests and JS syntax passed.
Compare six basic finite models with TLC 2.19. All agreed under global stuttering.
Phase 4. Add enabled and taken predicates, guarded fair search and vacuity detection. 12 TLC cases passed.
Phase 5. Generate reachable generalized Buchi products and independently evaluate lassos. Initial operator tests passed.
Expand differential tests. Subset oracle agreed on 6912 exhaustive instances and 10000 seeded cases. TLC campaign running.
Phase 6. Check mapped initials, observations, steps and abstract fairness. Refinement tests passed.
Phase 7. Report scoped outcomes and reject incomplete searches. Limits, unsupported depth and constant hashes passed.
Phase 8. Add deterministic parallel BFS and measure 10k and 100k graphs. Contended measurements retained pending isolated rerun.
Phase 9. Add protocol and stutter translations, 28672 fixed-point checks and 2000 nested-word cases. All 28 named TLC comparisons agreed.
Phase 10. Exercise four external production Protocol implementations with exact history replay. Nine finite environments passed expectations. Isolated benchmarks recorded.
Mutate 12 algorithm cases and one temporary production copy. 48 TLC checks agreed with safety and progress outcomes.
Demonstrate recurring retries and leader knowledge under a changing link and independently removable fairness assumptions.
Export graph and formula valuations, fairness, traces and F rankings. Independently check serialized wireless lassos.
