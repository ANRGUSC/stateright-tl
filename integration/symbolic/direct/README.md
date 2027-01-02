# Checking Rust without a prior reachable-state export

Two experiments answer different questions. Neither changes the default SRTL checker. Both check bounded safety only.

## Extracting a formula

The direct binary reads one Rust function with signature `fn step(s: [u64; N], input: u64) -> [u64; N]` for literal N. The initial words are zero, choices are in 0..K, and a nonzero final word marks failure. Compile and test the same source as standalone Rust. The parser is not a Rust type checker. It accepts immutable scalar bindings, constant array indices, integer arithmetic (+, *, / and % with constant divisors), comparisons, boolean expressions, scalar if/else and an array result. It rejects unsupported syntax such as loops, mutable references, calls and macros. Upper bounds on every intermediate through the horizon must fit a nonnegative signed 64-bit integer, including both arms of a conditional. This can conservatively reject valid code.

The extractor produces a shared expression DAG. Z3 gets unrolled bit-vector definitions and Manyan gets a TLA+ transition with simultaneous auxiliary equations. Each checks every prefix. Returned inputs must reproduce a failure in the DAG interpreter. The driver then runs each witness against native code. Auto selects Manyan if configured, otherwise Z3. This is a static preference based on these small schedules. Solver errors remain errors.

The [Raft](raft/README.md) and [Malachite](malachite/README.md) steps are hand-written scalar projections. There is no source-to-source translation of arbitrary actors or Driver internals. The native differential suites are validation, never solver inputs.

## Full native models

The generic lazy checker uses the existing SRTL Model API and safety predicates, without either scalar projection. It starts with initial states only. Each query asks for a path of at most depth minus one to a state whose outgoing transitions have never been requested. Only after a solver returns such a path does it invoke actions and next_state at that source, intern successors using native state equality and check their predicates. Native replay validates each edge of a reported violation. The output path contains local state IDs and stderr records the actions.

A path containing any unseen edge must have a first unseen edge. Its source would satisfy the frontier query. Thus an unsatisfiable frontier query suffices after all discovered states have been checked. A dead end has a known empty row. A cap or solver failure aborts. This assumes deterministic native steps, faithful equality and exhaustive actions within the model boundary.

This second approach extracts concrete transitions on demand and uses symbolic reachability over partial relations. A clean run still visits all reachable sources below the bound and pays repeated solver startup costs. Prefer native BFS for that workload. These trials do not demonstrate acceleration or automatic symbolic compilation of general Rust.

## Reproduce

From integration/symbolic with MANYAN and Z3 set as in [CI](../../../.github/workflows/symbolic.yml), default Cargo target directories, Python 3.10+, curl and tar:

```sh
cargo build --locked --bins
cargo test --locked --manifest-path direct/extract/Cargo.toml
cargo test --locked
target/debug/direct auto direct/raft/step.rs 16 8
python3 direct/check.py
cargo test --release --locked --manifest-path direct/raft/Cargo.toml
MAL_EXHAUSTIVE=1 python3 direct/malachite/check.py
cargo build --release --locked --manifest-path consensus/raft/Cargo.toml
python3 direct/full.py
```

The direct matrix covers both clean and faulty projections, three choices of backend and three horizons. The full matrix checks three-server Raft at depths 1, 2 and 3 and pinned Malachite with three honest drivers, faulty validator 3 (mask 1000), turn scheduling, one round and adversary budgets 0 (depths 2 and 8) and 1 (depth 8). Both solvers must agree with expected outcomes including the native self-election and missing-lock controls. The full-model checks do not read exported graphs.
