# Symbolic safety with Spock, Manyan, Z3 and Rust

See [direct and on-demand Rust extraction](direct/README.md) for runs without prior graph export.

See the [full-model Raft and Malachite campaign](consensus/README.md) for the graph-based checks and their scalability limits.

This experimental crate checks deterministic updates with one nondeterministic integer input per step. It is a separate entry point. Existing SRTL models, temporal semantics and default dependencies are unchanged.

## Automatic dispatch

Set `SPOCK` to the native Spock binary (tested with 0.22.0). The symbolic
CLI's `auto` mode and Rust `Problem::dispatch` now consider induction alongside
the existing BFS, Manyan and Z3 dispatcher. A `proved` verdict means unbounded
induction on the translated component. A `safe_through` verdict covers only
the requested depth. Both exit 0. Explicit backend choices, `Problem::check`,
and ordinary temporal model checking retain their bounded or existing semantics.
See [dispatch measurements and limits](DISPATCH.md).

## Run

From this directory with stable Rust, set MANYAN and Z3 to executable paths. The [CI recipe](../../.github/workflows/symbolic.yml) builds Manyan 0.40.2 and installs Z3 5.5.0. The Z3 command comes with the z3-solver Python wheel.

```bash
export MANYAN=/absolute/path/to/manyan Z3=/absolute/path/to/z3
cargo build --locked --release
target/release/srtl-symbolic auto raft 4096 4
target/release/srtl-symbolic manyan reno 1024 4
target/release/srtl-symbolic z3 ring 16 4 mutant
```

Arguments are engine (auto, bfs, manyan, z3), model (raft, reno, ring), number of inputs (1–4096), step bound (0–256), optional variant (ok or mutant) and optional time budget in milliseconds (default 10000). The JSON result records attempts, reason, elapsed time, verdict and replayed input prefix. Exit 0 means safe through the requested depth, 1 means violation and 2 means unknown or invalid invocation. The third example deliberately exits 1.

## Contract

A Problem has one initial vector, a nonempty integer alphabet [0, choices), simultaneous next-state expressions and a state predicate that is nonzero on failure. Use Problem::check with Options from the Rust API. For a custom model, translate its updates explicitly. The crate cannot infer symbolic semantics from opaque Rust closures.

* Conservative interval checks reject possible underflow, division by zero or arithmetic above signed 64-bit maximum. Comparisons return 0 or 1. Conditions accept any nonzero value. Division and remainder use positive constant divisors. The only observations are state safety predicates.
* Manyan receives typed TLA+ with a guarded integer and a retained input for ITF replay. Z3 receives a 64-bit unsigned bit-vector unrolling with a disjunction over all prefixes. Every step is total, so a shorter violating path always extends to the bound.
* The explicit engine implements stateright::Model and uses an exact bounded BFS with depth-free state keys, predecessor indices and a 500,000-state cap. It checks the last generated layer. All returned counterexamples are replayed by the shared Rust interpreter and trimmed at the first violation. Replay failure yields unknown.
* A solver success is trusted for this bounded translation. There is no equivalence proof. Never use it to conclude unbounded safety, fair liveness, CTL or CTL*. Those requests stay on existing verification paths.

## Automatic selection

Auto checks the initial state, favors BFS for tiny alphabets and one-step queries within the CLI domain, then uses alphabet size, vector length and horizon as inexpensive estimates. It tries Manyan first at 512 or more inputs, at 256 with at least five state words, or at 12 with at least eight words and four steps. For these larger queries it first tries up to eight constant-input prefixes of up to four steps. A probe can expose a violation but cannot return safety.

An unavailable or inconclusive backend permits fallback within the remaining budget. The first attempt reserves a quarter of the time if another engine is available. Z3 is the first symbolic fallback with a wide input or growing history. No measured case warrants paying its CLI overhead by default. Z3 is also independently selectable for cross-checking. Budgets are cooperative and include process handling overhead. Only direct solver processes are managed.

These are provisional thresholds for this interpreter. For deployment, make native transition cost a separate feature. Calibrate against the actual compiled model, estimate distinct successors and merging from a short sample, and retain timings per engine version, model family and host. Validate admissible reductions first. Avoid generating a complete state graph to select a symbolic solver.

## Evidence and reproduction

Run these in order with both solvers set. The measurement commands overwrite local CSV files.

```bash
cargo test --locked
python3 tests/upstream.py
cargo build --release --locked
python3 bench.py >results.csv
python3 tests/upstream.py --native
```

The [upstream test](tests/upstream.py) verifies file hashes before extracting 15 methods from [raft-rs](https://github.com/tikv/raft-rs/tree/b7a2521ac2fb5a68fab382eb62145f29ae1f4163) and [smoltcp](https://github.com/smoltcp-rs/smoltcp/tree/9061cfcd2806fba9c4e8352140ebc61fbe14ae24). Minimal structs supply fields used by those methods. The comparison covers 4,096 four-event sequences and 4,096 eight-event sequences per component, totaling 147,456 transitions. These are component models with arbitrary local events. Whole-system reachability is outside the experiment.

| Component | Input | Negative control |
|---|---|---|
| Raft Progress::maybe_update | acknowledged log index | stay paused after advancement |
| Reno loss and retransmission timeout | parity selects event, quotient by two gives flight in MSS | repeated timeout clears threshold |
| Full four-slot RingBuffer | dequeue then enqueue one payload | wrap read pointer to slot one |

The ring check uses a shift queue as a reference. Reno fixes MSS and receive window and represents usize::MAX by a distinct sentinel. See [workload assumptions](src/workloads.rs).

### Measured wall time

Five fresh processes per cell, median milliseconds on AMD EPYC 9V74, Rust 1.90 release build, GCC -O2 for Manyan. Native uses single-worker SRTL BfsChecker with the compiled upstream methods, fixed-size arrays and postconditions on generation including the cutoff layer. It ran separately on clean cases. The other engines ran in shuffled order and include translation, process startup and witness replay. Absolute differences close to startup time are noisy.

| Clean case | Depth | Native SRTL | IR BFS | Manyan | Z3 | Auto |
|---|---:|---:|---:|---:|---:|---:|
| Raft 4096 | 4 | 551.34 | 3896.09 | 40.78 | 106.99 | 56.24 |
| Raft 4096 | 1 | 2.03 | 2.85 | 6.10 | 21.75 | 2.94 |
| Raft 64 | 16 | 2.67 | 2.21 | 105.54 | 451.01 | 2.24 |
| Reno 1024 | 4 | 47.75 | 400.62 | 13.71 | 39.01 | 14.66 |
| Reno 256 | 4 | 4.30 | 26.08 | 12.64 | 40.52 | 13.42 |
| Ring 16 | 5 | 99.81 | 368.56 | 5.34 | 11.20 | 5.22 |

The larger ring and Raft cases favor Manyan by 18.7× and 13.5× against compiled BFS. The 64-input Raft case favors native BFS by about 39×. Reno at 256 shows why an interpreter-only comparison can mislead.

All 720 integrated runs matched expectations, including 360 replayed negative controls. The separate native control ran another 90 times. Among the three dispatchable engines, auto chose the lowest median for 22 of 24 calibration rows and 9 of 12 additional rows. The additional misses were clean Raft at 384, clean ring at 8 and the ring mutant at 14. These are sizes from known families. The compiled native control is not an automatic candidate.

[Integrated medians](results.csv) · [Trial timings and witnesses](trials.csv) · [Compiled native timings](native.csv)
