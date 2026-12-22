# Crossover experiment: explicit tally BFS vs incremental SMT

This is a follow-up to the [four-validator feasibility demo](README.md). It
varies only the number of equal-weight validators N and the delivery bound D.
The real, pinned Malachite `VoteCount`, two candidate values, one phase/round,
first-vote-wins behavior, and quorum property are unchanged. Duplicate and
conflicting deliveries are still admitted. No consensus-engine wiring, SMT
translation, or new framework is introduced.

## Reproduce

Use the same pinned checkout and prerequisites as the original demo. From the
repository root:

```sh
python3 integration/adaptive-smt/examples/malachite/scale.py ../malachite
```

Defaults: N=D=4..12, 3 alternating-order fresh-process repetitions for each
method, 8-second SMT case budget and 45-second explicit budget (outer process
grace 2 s). Results go to
`target/malachite/tally-smt/scale-results.csv`. Options include `--scopes`,
`--repetitions`, `--modes`, `--solver-timeout`, `--explicit-timeout`,
and `--output`. The input bound is deliberately limited to N=4..12 and
D=1..24. Long/unfinished cases are reported as timeouts, not passes.

## Comparison

- **Explicit:** the exact same Rust harness generalized over N and D. Each
  transition calls the real tally; the independent first-vote array provides
  the property oracle. Stateright-TL BFS merges equal states (including depth).
  For D>=1, states at depth d are
  `sum(C(N,k)*2^k, k=1..min(N,d))`. This is a check of both graph coverage
  and fairness of the comparison, since histories are not retained as states.
- **Cold:** one new Z3 QF_BV solver, append D steps, ask if **any** prefix
  violates the property in one query.
- **Rebuild:** for every depth d, build the complete depth-d model in a new
  solver and ask about the property at d. This checks the same series of
  prefix-depth properties as incremental.
- **Incremental:** one solver, append a transition, push a violation at each
  depth, check it, pop, and retain the proved nonviolation assertion. This
  reuses the context and transition constraints and previously proved facts.
- **Lemmas:** same incremental solver, also prove at each depth that the
  mask-based "new validator" predicate agrees with the independent history
  predicate and that both counts agree with the historical oracle. Only after
  UNSAT are these relations asserted for subsequent queries. The original
  safety property is still checked at every depth, including for the negative
  control. If a relation is false or unchecked, it cannot be assumed.

The optimized SMT representation is different from the original integer
encoding: a bounded bit-vector seen-address mask, two counters and independent
history predicates comparing each new address to all prior addresses. Counter
width represents 0..N (no overflow since a validator contributes at most once).
Address bounds exclude unused bit patterns. The quorum query is equivalent to
the real strict threshold `3 * weight > 2 * N`, i.e. weight >=
`floor(2*N/3)+1`. The Rust checker independently asserts the pinned threshold
parameter agrees with this value. The new encoding is **handwritten**, not a
compiler result. Timing comparisons among the four SMT modes use the same
encoding; differences from the original pilot also include the encoding change.

## Correctness validation

The original integer-encoding demo was rerun after parameterizing the Rust
harness: 4,681/4,681 histories and the negative control still pass. The new
bit-vector encoding was separately tested with every prefix, without retaining
any proved safety/equivalence lemmas, at N:D = 4:4 (4,681), 5:3 (1,111), and
6:3 (1,885), i.e. **7,677 prefixes with all six queried outputs matched**.
All four SMT modes also found a positive violation in a 6:6 wrong-threshold
fixture (>1/3 instead of >2/3); the actual witnesses were replayed using the real
tally and the fixture threshold. The explicit 6:6 fixture likewise failed.

At larger scopes, exhaustive explicit safety exploration and each completed
SMT bounded verdict agree. We do not claim an exhaustive differential comparison
of all histories at the larger scopes, nor an unbounded proof/certified
translation. The actual Malachite implementation is unchanged.

## Observed timings and crossover

December 21, 2026; AMD EPYC 9V74 x86-64 Linux, Rust 1.100.1 release
(debug assertions and overflow checks enabled), Python 3.12.16, Z3 4.15.4.
Same environment as initial pilot. Medians of 3 fresh-process wall times in
seconds; compilation, output-by-output differential checking and negative
controls excluded from each timed path. All successful runs checked every
prefix through D. A timeout is not an UNSAT result.

| N=D | Explicit states | Transitions | BFS | Cold | Rebuild | Incremental | Lemmas | BFS / incremental |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 4 | 185 | 840 | 0.0017 | 0.1558 | 0.2682 | 0.0941 | 0.1082 | 0.02x |
| 5 | 643 | 4,010 | 0.0038 | 0.1422 | 0.1705 | 0.1110 | 0.1366 | 0.03x |
| 6 | 2,181 | 17,436 | 0.0062 | 0.1256 | 0.2442 | 0.1405 | 0.1268 | 0.04x |
| 7 | 7,283 | 71,358 | 0.0183 | 0.1917 | 0.2347 | 0.1567 | 0.1629 | 0.12x |
| 8 | 24,049 | 279,824 | 0.0686 | 0.2207 | 0.8136 | 0.1459 | 0.1396 | 0.47x |
| **9** | **78,723** | **1,062,738** | **0.3229** | 0.2700 | 0.6523 | **0.1738** | 0.1825 | **1.86x** |
| 10 | 255,869 | 3,936,420 | 1.2608 | 1.3774 | 1.9361 | 0.2266 | 0.1840 | 5.56x |
| 11 | 826,675 | 14,289,638 | 4.4830 | 1.8473 | 6.5231 | 0.2409 | 0.2657 | 18.61x |
| 12 | 2,657,193 | 51,018,072 | 18.4253 | timeout (0/3) | timeout (0/3) | 0.3806 | 0.2742 | 48.41x |

[Raw 135 measurements](../../benchmarks/malachite/scale-results.csv) include CPU time, internal check
time, solver construction and query timings, completed depth, query count and
outcome. All 27 explicit runs passed; all 54 incremental/lemma runs returned
UNSAT. Cold and rebuild each completed 24/27 runs, timing out all 3 times at
12 validators. On this measured diagonal, crossover of wall medians occurs
at N=D=9; one individual incremental repetition at N=9 was slower than its
nearby explicit run, so treat N=9 as a transition region, not a universal
threshold. N=10..12 show a clear advantage in every repetition. At N=12,
the lemma variant was 67.2x faster than explicit BFS.

### What reuse buys

Rebuild vs incremental checks the same sequence of bounded depth properties:
at N=10 the end-to-end median falls from 1.9361 s to 0.2266 s (8.54x); at
N=11 from 6.5231 s to 0.2409 s (27.08x). At N=12 fresh one-shot and rebuild
both time out, while incremental completes every prefix.

| N=D | SMT method | Context/model setup (s) | Queries only (s) | Internal total (s) |
|---:|---|---:|---:|---:|
| 10 | Cold | 0.0278 | 1.1356 | 1.1811 |
| 10 | Rebuild | 0.1445 | 1.6039 | 1.8301 |
| 10 | Incremental | 0.0287 | 0.0809 | 0.1205 |
| 10 | Lemmas | 0.0250 | 0.0685 | 0.1043 |
| 12 | Incremental | 0.0494 | 0.2029 | 0.2740 |
| 12 | Lemmas | 0.0316 | 0.1175 | 0.1741 |

Internal total includes assertion/solver administration outside the timed
queries; whole-process wall includes Python/Z3 import and teardown. Individual
medians need not add exactly. Reuse reduces **both** formula construction and
solver search, with an additional benefit from checked stronger relations in
some scopes. It is not just removal of Python import overhead.

### Fixed validator count, increasing depth

A second sweep fixes N=10 and varies D (quorum requires 7 unit votes, so
there cannot be a genuine quorum before depth 7). Command:

```sh
python3 integration/adaptive-smt/examples/malachite/scale.py ../malachite \
  --scopes 10:4,10:6,10:7,10:8,10:9 \
  --modes explicit,cold,incremental,lemmas --skip-validation \
  --output target/malachite/tally-smt/depth-results.csv
```

| Depth | Explicit states | BFS (s) | Cold (s) | Incremental (s) | Lemmas (s) |
|---:|---:|---:|---:|---:|---:|
| 4 | 5,901 | 0.0092 | 0.1085 | 0.0981 | 0.1198 |
| 6 | 44,509 | 0.0939 | 0.1080 | 0.1063 | 0.1332 |
| 7 | 85,893 | 0.2169 | 0.1157 | 0.1348 | 0.1457 |
| 8 | 138,797 | 0.4514 | 0.1964 | 0.3247 | 0.1703 |
| 9 | 196,821 | 0.7481 | 0.5311 | 0.1542 | 0.1717 |

[Raw 60 measurements](../../benchmarks/malachite/depth-results.csv). All checks succeeded on all three
repetitions. The wall-median crossover appears at depth 7 (~86,000 states)
for this fixed validator count, supporting the diagonal result. Incremental
is not uniformly fastest among SMT modes, and timings show host noise.

### Instruction counts near crossover

Callgrind 3.24.0 on N=D=9, one whole-process instrumented run per method
([raw counts](../../benchmarks/malachite/scale-profile.csv)):

| Method | Guest user-space instructions (Ir) | BFS / method |
|---|---:|---:|
| Explicit | 2,800,764,910 | 1.00x |
| Incremental | 716,390,075 | 3.91x |
| Lemmas | 759,453,012 | 3.69x |

All three instrumented runs completed with the expected verdict. Reproduce
from the repository root after building:

```sh
valgrind --tool=callgrind --callgrind-out-file=/tmp/bfs9.out \
  target/malachite/tally-smt/target/release/tally scale 9 9
valgrind --tool=callgrind --callgrind-out-file=/tmp/smt9.out \
  python3 integration/adaptive-smt/examples/malachite/scale_smt.py 9 9 incremental --timeout-ms 120000
valgrind --tool=callgrind --callgrind-out-file=/tmp/lemma9.out \
  python3 integration/adaptive-smt/examples/malachite/scale_smt.py 9 9 lemmas --timeout-ms 120000
```

These are software-counted guest instructions, including startup and
Python imports, not hardware performance counters. Hardware PMU counters
were not available; profiling timings are deliberately not compared.

## Interpretation and possible reverse direction

This is positive evidence for a **component-specific** SMT accelerator:
the efficient symbolic representation compresses the large set of possible
first-vote assignments, while incremental checking avoids repeated model
construction and solver work. The measured crossover depends on this
particular state representation, encoding, property, machine and process
boundary. An optimized native solver integration may move it; a different
property or transition system may reverse it. There is no proof of a
general performance advantage or of whole-consensus correctness.

The reverse hybrid is also plausible for hardware checking: project the
RTL to a small finite control-state abstraction, explore that graph
explicitly using nondeterministic datapath-derived inputs, and give
the solver a compact invariant over reachable control states (or a
time-indexed control-state restriction for bounded checking). Keep the
full RTL transition relation for registers, datapaths and memories.
The abstraction must include every concrete transition: check reset
coverage and inductiveness or a sound simulation relation in SMT before
using it to prune. Concretely executing a few input traces does not
justify excluding other states. Benchmark the saved solver time **including**
abstraction exploration and certification costs, using the same property and
depth. This reverse experiment remains a proposal, not an implemented result.
