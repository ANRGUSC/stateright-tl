# Feasibility: SMT vs explicit exploration of Malachite's vote tally

**Result:** exhaustive bounded agreement; no speedup for this tiny case. This is a
handwritten model of one component, **not** a Rust-to-SMT translator or consensus
engine verification.

Follow-up: [scaling and persistent-solver crossover experiment](SCALING.md). The
original four-validator measurements below are retained as the initial baseline.

## Reproduce

From the Stateright-TL repository root on Linux, with Rust/Cargo, Python 3 and
an external Malachite checkout (the same setup as the [existing integration](../../../malachite/README.md)):

```sh
git clone https://github.com/circlefin/malachite.git ../malachite
git -C ../malachite checkout 0a7347f3a73202336459626563dfef1bdf9546d1
python3 -m pip install -r integration/adaptive-smt/examples/malachite/requirements.txt
```

Then **one command** builds the release binary, runs both safety checks, checks
the negative control, replays the SMT witness, compares every prefix, and reports timing:

```sh
python3 integration/adaptive-smt/examples/malachite/run.py ../malachite
```

Optional: append `--repetitions 25 --perf --callgrind` to repeat timings and
attempt hardware counters (Linux perf) and software instruction counts (Valgrind
Callgrind). Neither profiler is necessary for correctness. A missing/unusable
profiler is reported rather than substituted with model-checker operations.
Cargo uses the committed dependency lockfile; the existing `run.py` pin check
validates the external checkout before building. No upstream source edits.

## Component and assumptions

Pinned Malachite **v0.9.0 plus later commits**, commit
[`0a7347f3`](https://github.com/circlefin/malachite/tree/0a7347f3a73202336459626563dfef1bdf9546d1).
The smallest relevant API is
[`VoteCount<Ctx>`](https://github.com/circlefin/malachite/blob/0a7347f3a73202336459626563dfef1bdf9546d1/code/crates/core-votekeeper/src/count.rs):
`add`, `get`, `sum`, `is_threshold_met`. We reuse the integration's
[`context.rs`](../../../malachite/context.rs) and directly depend on the two needed Malachite crates
(core-types and core-votekeeper, plus peer transitively), not the driver. Existing upstream tests are
[`vote_count_nil`, `vote_count_value`](https://github.com/circlefin/malachite/blob/0a7347f3a73202336459626563dfef1bdf9546d1/code/crates/core-votekeeper/src/count_tests.rs)
and
[`threshold_param_is_met` and boundary/reference tests](https://github.com/circlefin/malachite/blob/0a7347f3a73202336459626563dfef1bdf9546d1/code/crates/core-types/src/threshold.rs).
These sources establish the intended threshold and duplicate semantics; the
upstream test suite itself was not rerun (its test context pulls in other engine
components).

- One recipient's tally; height 1, round 0, prevote only, four known validators
  of unit weight, values 1 and 2, at most four deliveries.
- Each delivery chooses any of eight (validator, value) pairs; exact duplicates
  and conflicting second votes are admissible. `VoteCount::add` ignores *all*
  subsequent votes from an already counted address, not just duplicates.
- Default `ThresholdParams::quorum = TWO_F_PLUS_ONE` and `is_met` use
  strict cross-multiplication: `3 * weight > 2 * total`. Total = 4, hence
  quorum requires at least 3 distinct unit weights (also asserted at runtime).
- No nil, certificate replacement, unknown validator, networking, signature
  verification, timers, round changes, output-event suppression or liveness.
  The check concerns the tally query, not the outer keeper's certificate/events.

## Two checks and differential validation

- `tally.rs`: Stateright-TL's one-thread explicit BFS invokes the real
  `VoteCount::add` on each transition. Its state contains the real tally, depth
  and an independent array of first votes. A state property checks that a
  positive quorum query for either value implies at least three distinct
  matching first votes. Different delivery histories may merge only when their
  model states agree (including depth and real tally).
- `smt.py`: Z3 unrolls four deliveries with integer action/count variables and
  per-address seen flags. Count increases only on an unseen address; the
  independent oracle counts first occurrences directly from the action history.
  The solver asks if **any** of the four prefixes violates the same implication.
  Every shorter admissible history extends to four deliveries, so the single
  query covers depths 1–4; the empty state is trivially safe.
- Independent differential traversal exports all histories from the Rust
  transitions, including the empty prefix, without state merging. Z3 fixes each
  prefix and obtains both value counts, their sum, both quorum flags, and the
  most recent add return (sentinel -1 initially). All six fields are compared,
  not merely the final verdict. Prefix coverage is checked independently:
  `1 + 8 + 64 + 512 + 4096 = 4681`.

## Observed results

| Check | Result |
|---|---|
| Real Rust explicit safety | PASS; 185 unique states, 841 generated (840 transitions) |
| Z3 bounded violation query | UNSAT |
| Every admissible prefix | 4,681/4,681 matched, all six fields |
| Local wrong-threshold fixture | Explicit FAIL; Z3 SAT; witness replayed |

Stateright reports max depth 5 because it counts the initial state as depth 1;
there are only four deliveries. No history retention artificially inflates
the explicit checker state count.

Negative control: pass `F_PLUS_ONE` (>1/3 = 2-of-4) instead of the quorum
parameter to the unmodified tally query. Both checkers keep the oracle at
3. The observed Z3 witness `2257` encodes deliveries `(v1,1), (v1,1),
(v2,2), (v3,2)`. After the last delivery value 2 has only two distinct
votes. The fixture reports quorum, the real default does not. The runner
replays the actual solver witness in Rust (it need not be the shortest).

## Performance

Measured December 21, 2026, AMD EPYC 9V74 x86-64 Linux 6.18.64,
Rust 1.100.1 release with debug assertions and overflow checks,
Python 3.12.16, Z3 4.15.4. Alternating fresh-process checks, 25 repetitions;
medians in milliseconds, except instructions.

| Metric | Explicit BFS | Z3 |
|---|---:|---:|
| Whole-process wall | 2.427 | 97.197 |
| Whole-process user + system CPU | 1.831 | 96.706 |
| Checker internal (includes setup and check) | 0.582 | 24.521 |
| SMT context, model, assertion setup | — | 15.241 |
| SMT solve only | — | 9.783 |
| Whole-process wall range | 1.864–4.593 | 86.441–242.395 |
| Callgrind 3.24.0 Ir (one run each) | 2,481,213 | 418,424,564 |

`perf` was unavailable in the container; a direct hardware event probe also
failed. Callgrind counts instrumented guest user-space instructions, not
native PMU retirements or kernel instructions. It includes startup (notably
Python and Z3 imports); profiling runs' wall times are not used. Build,
negative control and differential traversal are excluded from both check
timings (differential comparison took 2.534 s). Internal setup includes
creating the Z3 context, building the formula and asserting it; the
whole-process row includes Python import and process startup. Independent
medians need not sum exactly.

This prototype is ~40x slower end-to-end and ~42x slower internally than
merged-state BFS, with ~169x more whole-process guest instructions. The
explicit graph is extremely small, and solver/formula construction overhead
dominates. The result demonstrates agreement, **not acceleration**; it does not
predict crossover for larger models, an optimized native solver integration,
or other parts of Malachite. A future experiment could vary the bounded
state-space size and reuse the solver context; neither is needed to establish
feasibility here.
