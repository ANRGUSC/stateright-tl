# Adaptive induction for symbolic safety checks

Use the existing symbolic Problem (initial vector, finite input alphabet, simultaneous updates and bad-state expression). The new Problem::adaptive entry point returns either Answer::Proved for induction or Answer::Bounded with the original outcome, including violations and unknowns. Existing Problem::check and the default CLI are unchanged.

## Reproduction

In integration/symbolic, use the native Linux x64 Spock 0.22.0 binary from spock-cli and Manyan 0.36.2 built as in the symbolic workflow. Set SPOCK and MANYAN to absolute binary paths. The native Spock binary avoids the Node launcher. No Z3 is configured for this comparison.

```sh
cargo build --release --locked --bin adaptive
cargo test --release --locked
target/release/adaptive portfolio raft 2048 6 ok
target/release/adaptive auto raft 2048 6 ok
target/release/adaptive portfolio reno 2048 6 mutant
target/release/adaptive portfolio tally 6 6 ok
python3 bench_induction.py > results.csv
```

## Policy and trust boundary

Only Auto mode, at least 512 choices, depth at least two, a configured prover and at least 100 ms of budget qualify. This is a conservative heuristic for this pilot. A cheap constant-input probe can find shallow faults first. Otherwise the policy tries proof first, allowing at most one quarter of the timeout capped at 250 ms for translation and the solver, then gives the remaining budget to the existing dispatcher. Host validation and cleanup can add overhead. No parallel worker is needed.

The translator computes an interval enclosure from the initial state. It recognizes lower clamps in nested conditionals, including Reno's minimum threshold. It rejects arithmetic outside the existing portable domain and skips induction if the enclosure does not stabilize in 16 iterations. The generated invariant explicitly requires both the enclosure and absence of a bad state. This matters because a bound checked at six steps cannot justify machine arithmetic at arbitrary depths. An ACK input is chosen afresh at every step. Proofs have no depth bound but retain the fixed input range and initial state.

Only a successful complete version-1 JSON proof report with all obligations proved and nothing unchecked counts. Deadlock checking is disabled because the query only asks for state safety. A failed induction step can start from an unreachable state. All failures, timeouts and unsupported translations fall back, with any reported violation replayed against the IR. Tests include an unreachable induction counterexample and a fault triggered only by input 511.

Trust includes the component model, translator, Spock and its native solver. There is no Lean certificate or equivalence proof linking these models to upstream Rust. This path does not handle fairness, CTL*, liveness, arbitrary Rust or graph exports.

## Measurement

Linux release build. Five runs per policy and variant, alternating order, fresh processes, Spock cache off, one Spock worker. The timer covers dispatch, translation, subprocess startup, checking and fallback. It excludes the outer CLI startup, shared model construction and extra CLI replay assertion. Each call has a four-second budget. Raw rows are in [induction.csv](induction.csv). Compare medians in milliseconds for correct models. Raft progress and Reno loss/timeout use the existing symbolic workloads at depth six. The tally is a new reduced Malachite-style model with two values, equal weights and first vote per validator. It checks incremental quorum reports against stored ballots at depth equal to validator count. The mutant lowers the quorum threshold. This is not the upstream consensus implementation.

| Model | Inputs or validators | Auto ms | Portfolio ms | Auto / portfolio | Proof attempted |
|---|---:|---:|---:|---:|---|
| raft | 16 | 0.068 | 0.072 | 0.94 | False |
| raft | 256 | 15.605 | 16.603 | 0.94 | False |
| raft | 512 | 87.405 | 16.202 | 5.39 | True |
| raft | 2048 | 70.851 | 9.641 | 7.35 | True |
| raft | 4096 | 65.013 | 8.604 | 7.56 | True |
| reno | 16 | 0.088 | 0.087 | 1.01 | False |
| reno | 256 | 31.173 | 46.988 | 0.66 | False |
| reno | 512 | 23.582 | 20.747 | 1.14 | True |
| reno | 2048 | 29.533 | 18.997 | 1.55 | True |
| reno | 4096 | 24.986 | 15.525 | 1.61 | True |
| tally | 4 | 0.155 | 0.158 | 0.98 | False |
| tally | 6 | 446.361 | 439.316 | 1.02 | False |
| tally | 8 | 3067.992 | 3045.145 | 1.01 | False |

All 30 eligible correct checks proved safety for all depths. The other 35 correct portfolio runs and 65 baseline runs returned bounded safety. Each policy found and replayed all 65 faulty cases. Wide-input mutants were caught by the probe before invoking Spock. The integration tests separately exercise failed induction and fallback.

The 30 eligible correct runs took 1.727 s in aggregate with auto versus 0.473 s with the portfolio (3.65x). Across the full mix each policy ran 130 times, taking 19.738 s versus 18.432 s (6.6% less). This mix is dominated by the eight-validator tally. At 256 inputs Reno was slower even though both modes took the same Manyan path. Five samples are insufficient to infer a stable penalty there. The aggregate is workload-dependent and includes variation on skipped cases.

Keep this opt-in. Before enabling by default, measure failed-proof overhead on more wide models, check the translation against upstream traces and compare concurrent scheduling. A failed proof can cost up to the reserved solver budget before fallback. The 512 threshold is a pilot heuristic. The proof scope is limited to the IR and the component slices here.
