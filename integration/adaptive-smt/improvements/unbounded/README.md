# Unbounded proofs from the same transition relations

The rest of this directory uses Z3 for bounded checks: no violation within D steps. This experiment asks whether the same relations can prove there is **no violation at any depth**, including for input domains that explicit search cannot enumerate. The explicit competitor is BFS on the same Rust models with the depth field removed, which also gives an unbounded verdict once its frontier is empty. It uses no symmetry reduction: [`../baseline`](../baseline) shows that ack, allocation, lock and the tally shrink to at most 153 states up to N=16 (12 for the tally), so "over 30 s" or a dash in those rows is a limit of plain BFS, not of explicit search.

```sh
. integration/adaptive-smt/improvements/env.sh   # any environment with extraction/requirements.txt
python integration/adaptive-smt/improvements/unbounded/run.py --malachite ../malachite          # everything, rewrites the CSVs and tables
python integration/adaptive-smt/improvements/unbounded/run.py --quick --malachite ../malachite  # tests plus a small benchmark
python integration/adaptive-smt/improvements/unbounded/prove.py houdini malachite 32            # one proof
python integration/adaptive-smt/improvements/unbounded/run.py --table                           # tables from the CSVs
```

## Verdicts

* `PROVED` means no reachable state violates the property at any depth, for this N or this input range only. Nothing is proved for all N at once.
* `REFUTED` comes with concrete inputs, which `run.py` replays in native Rust. Spacer reports no inputs.
* `UNKNOWN`, a timeout and a solver crash are never safety.

A possible arithmetic overflow counts as a violation. It is never assumed away.

## Methods

`fail(s, i)` is the negated property or an overflow. T is one step. Every claim has a base case from the initial state and a step case from arbitrary states.

| Method | What it does |
|---|---|
| `kind` | k-induction, k = 0, 1, 2, ... The step starts in **any** state, reachable or not. k=0 means the property holds in every state, so no induction is needed. |
| `simple` | The same, with all states on the step path distinct |
| `houdini` | Tries k ≤ 1. If that fails, it instantiates templates, drops those that a sampled native execution contradicts, then drops every candidate that Z3 cannot show to hold initially and be preserved. Survivors are proved facts and strengthen the final step. |
| `spacer` | Z3's Horn-clause engine, default settings, given the same T |

The templates are constants, bounds, bit and mask relations, ratios, popcount against a counter, bits that always agree (register correspondence), and versions of each guarded by the control phase. Every proof in the first table below, Spacer's included, is rechecked in fresh solvers (`Prover.certify`). These are the same Z3 build and the same encoding, so a Z3 or encoding bug could pass both. Proofs at the other timed sizes are not rechecked.

## The tally without its history

The published encoding decides whether a delivery is a validator's first vote by comparing it with every earlier delivery, so its formula grows with depth. Here the oracle is two masks, `firstA` and `firstB`. A delivery sets the validator's bit in the mask for its value if and only if the bit is in neither mask. A bit is therefore set exactly when that validator's first vote had that value, and a mask never forgets. The oracle never reads the tally's `seen` mask or counters. That they agree is the invariant Z3 must prove: `firstA|firstB == seen` and `popcount(firstV) == countV`.

`run.py` compares the masks with the first occurrences in each of the 4,681 delivery histories up to four validators and four deliveries, and with the oracle in `tally.rs` along longer runs at 13, 32 and 64 validators.

One trick mattered. Proving that a popcount is preserved is hard while the voter is symbolic, and easy once it is fixed. The proof enumerates the 2N possible votes and leaves the state symbolic. This is a small explicit/symbolic split inside an inductive step.

## Tests

* The depth-free Rust matches the published binaries on every history in small scopes, and the encoding matches both, mutants included. For the tally, the comparison is with the patched copy only. Long native walks check the encoding at larger N.
* `exact.rs` runs the extracted methods from arbitrary, boundary-heavy u64 states in an overflow-checked and a wrapping build. Panics must coincide with the overflow term, and results with the encoding and with a Python-integer specification.
* The interesting events (a quorum, a repeated loss and so on) are reachable and replay natively at the N listed first for each model, so those claims are not vacuous.
* Each mutant yields a violation that replays natively. No method proves it, and the correct model's invariant fails its certificate on the mutant.

## Results

`run.py` rewrites everything between the markers from [`proofs.csv`](proofs.csv), [`counts.csv`](counts.csv) and [`results.csv`](results.csv). Check the timing statements under *Reading the results* against the table after a rerun.

<!-- table -->
| Model | N or largest input | kind | simple | houdini | spacer |
|---|---|---|---|---|---|
| ack | 8 | proved, k=1 | proved, k=1 | proved, k=1 | proved |
| allocation | 8 | proved, k=1 | proved, k=1 | proved, k=1 | proved |
| queue | 8 | proved, k=32 | proved, k=32 | proved, k=0 | proved |
| monitor | 8 | proved, k=16 | proved, k=16 | proved, k=0 | proved |
| lock | 8 | proved, k=1 | proved, k=1 | proved, k=1 | proved |
| malachite | 8 | unknown | unknown | proved, k=0 | unknown |
| raft | 2047 | proved, k=0 | proved, k=0 | proved, k=0 | proved |
| reno | 2047 | unknown | proved, k=2 | proved, k=0 | proved |
| raft | 2^64-2 | proved, k=0 | proved, k=0 | proved, k=0 | proved |
| reno | 2^55-1 | unknown | proved, k=2 | proved, k=0 | proved |
| reno-raw | 2^64-1 | unknown | proved, k=2 | proved, k=0 | proved |
| reno-config | floor((2^64-1)/3) | unknown | proved, k=2 | proved, k=1 | proved |

| Model | Invariants kept by Houdini, after deletion |
|---|---|
| queue (8) | `x[1] == z[0]`; `x[3] == z[1]`; `x[5] == z[2]`; `x[7] == z[3]`; `x[9] == z[4]`; `x[11] == z[5]`; ... (19 in total) |
| monitor (8) | `phase==1 -> x[1] == y[1]`; `phase==2 -> x[3] == y[1]`; `phase==3 -> x[5] == y[1]`; `phase==4 -> x[7] == y[1]`; `phase==5 -> x[9] == y[1]`; `phase==6 -> x[11] == y[1]`; ... (18 in total) |
| malachite (8) | `popcount(firstB) == countB`; `firstA\|firstB == seen`; `popcount(firstA) == countA` |
| raft (2047) | `none needed` |
| reno (2047) | `ssthresh >= 2048`; `mss == 1024`; `cwnd >= 1024` |
| raft (2^64-2) | `none needed` |
| reno (2^55-1) | `ssthresh >= 2*mss`; `mss == 1024`; `cwnd >= 1024` |
| reno-raw (2^64-1) | `ssthresh >= 2*mss`; `mss == 1024`; `cwnd >= 1024` |
| reno-config (floor((2^64-1)/3)) | `mss <= param` |

| First failing domain | Native replay |
|---|---|
| raft 2^64-1 | state+input [3, 5, 1, 18446744073709551615]: checked build PANIC; wrapping build [18446744073709551615, 5, 0, 1] |
| reno 2^55 | state+input [2048, 1024, 18446744073709551615, 65536, 0, 0, 36028797018963968]: checked build the harness computes (a/2)*1024 itself, outside the extracted method; wrapping build None |
| reno-config floor((2^64-1)/3)+1 | state+input [2048, 6148914691236517206, 18446744073709551615, 6148914691236517203, 0, 0, 0, 0]: checked build PANIC; wrapping build [6148914691236517205, 6148914691236517206, 12297829382473034412, 6148914691236517203, 1, 0] |

Median wall ms, whole process, 3 run(s) per cell (1 for BFS cells over 8 s). Other processes used more than 10% of a core (at least 40 ms) in 0 of 382 timed runs. Shorter disturbances do not show. A dash was not run.

| Model | N or largest input | BFS to fixpoint | BFS states | auto proof | k-ind | simple path | Spacer |
|---|---:|---:|---:|---:|---:|---:|---:|
| ack | 8 | 5 | 512 | 167 | 130 | 164 | 159 |
| ack | 12 | 16 | 8192 | 134 | - | - | - |
| ack | 14 | 53 | 32768 | 143 | - | - | - |
| ack | 16 | 215 | 131072 | 134 | - | - | - |
| ack | 24 | over 30 s | - | 145 | - | - | - |
| ack | 32 | - | - | 142 | - | - | - |
| allocation | 8 | 14 | 6561 | 127 | 127 | 137 | 136 |
| allocation | 12 | 1,448 | 531441 | 133 | - | - | - |
| allocation | 14 | 23,410 | 4782969 | 136 | - | - | - |
| allocation | 16 | over 30 s | - | 124 | - | - | - |
| allocation | 24 | - | - | 124 | - | - | - |
| allocation | 32 | - | - | 135 | - | - | - |
| lock | 8 | 4 | 9 | 133 | 126 | 137 | 128 |
| lock | 12 | 5 | 13 | 128 | - | - | - |
| lock | 14 | 5 | 15 | 131 | - | - | - |
| lock | 16 | 4 | 17 | 131 | - | - | - |
| lock | 24 | 5 | 25 | 145 | - | - | - |
| lock | 32 | 5 | 33 | 126 | - | - | - |
| queue | 6 | 7 | 4096 | 244 | - | - | - |
| queue | 8 | 66 | 65536 | 304 | 647 | 3,020 | 3,787 |
| queue | 10 | 2,069 | 1048576 | 293 | - | - | - |
| queue | 12 | over 30 s | - | 300 | - | - | - |
| queue | 16 | - | - | 354 | - | - | - |
| monitor | 6 | 24 | 40960 | 638 | - | - | - |
| monitor | 8 | 1,200 | 786432 | 1,056 | 374 | 1,114 | 1,133 |
| monitor | 10 | over 30 s | - | 1,385 | - | - | - |
| monitor | 12 | - | - | 2,006 | - | - | - |
| monitor | 16 | - | - | 2,939 | - | - | - |
| malachite | 8 | 19 | 6561 | 327 | unknown | unknown | unknown |
| malachite | 12 | 2,185 | 531441 | 479 | - | - | - |
| malachite | 14 | over 30 s | - | 454 | - | - | - |
| malachite | 16 | - | - | 565 | - | - | - |
| malachite | 32 | - | - | 1,406 | - | - | - |
| malachite | 64 | - | - | 5,118 | - | - | - |
| raft | 255 | 8 | 253 | 161 | - | 118 | 135 |
| raft | 1023 | 49 | 1021 | 145 | - | 128 | 144 |
| raft | 2047 | 165 | 2045 | 127 | - | 136 | 152 |
| raft | 4095 | 681 | 4093 | 126 | - | - | - |
| raft | 8191 | 2,774 | 8189 | 136 | - | - | - |
| raft | 16383 | 11,419 | 16381 | 128 | - | - | - |
| raft | 32767 | over 30 s | - | 150 | - | - | - |
| raft | 4294967295 | - | - | 127 | - | - | - |
| raft | 2^55-1 | - | - | 144 | - | 163 | 132 |
| raft | 2^64-2 | - | - | 128 | - | 175 | 172 |
| reno | 255 | 10 | 373 | 331 | - | 747 | 1,051 |
| reno | 1023 | 67 | 1525 | 467 | - | 737 | 1,186 |
| reno | 2047 | 298 | 3061 | 315 | - | 841 | 938 |
| reno | 4095 | 1,182 | 6133 | 399 | - | - | - |
| reno | 8191 | 5,241 | 12277 | 361 | - | - | - |
| reno | 16383 | 18,972 | 24565 | 325 | - | - | - |
| reno | 32767 | over 30 s | - | 386 | - | - | - |
| reno | 4294967295 | - | - | 359 | - | - | - |
| reno | 2^55-1 | - | - | 474 | - | 850 | 1,283 |
| reno-raw | 2^64-1 | - | - | 463 | - | 779 | 1,458 |
| reno-config | floor((2^64-1)/3) | - | - | 2,184 | - | 1,425 | 1,458 |

| Callgrind guest instructions | Largest input | Method | Millions |
|---|---:|---|---:|
| raft | 255 | bfs | 15 |
| raft | 1023 | bfs | 225 |
| raft | 2047 | bfs | 900 |
| raft | 255 | houdini | 411 |
| raft | 2^64-2 | houdini | 479 |
| reno | 255 | bfs | 26 |
| reno | 1023 | bfs | 412 |
| reno | 2047 | bfs | 1,651 |
| reno | 255 | houdini | 1,670 |
| reno | 2^55-1 | houdini | 2,397 |
<!-- end -->

## Reading the results

* **The proof cost for Raft and Reno barely depends on the input domain.** The formula is the same and only one constant changes. The Callgrind table shows this without timing noise: from 2^8 inputs to the largest provable domain, the count rises by less than half, solver search included. BFS visits about D states with D inputs each, so its work grows as D². More hardware moves its limit by a few doublings. It does not reach 2^64.
* **These two proofs are easy for a reason.** Raft's property is a contract of one method call: it holds from every state (k=0), so reachability plays no part. Reno needs three small facts. A function-level verifier would find the same thing.
* **BFS stays the better tool for small graphs.** `lock` has N+1 states and BFS should win at every N the encoding allows. For the others, compare the BFS and auto-proof columns row by row: BFS time follows the state count, while the proof pays a fixed startup and grows slowly with N.
* **Plain k-induction is fragile.** It proves the queues only by flushing the whole 32-bit word, and never proves the tally or Reno, because a bad unreachable state can repeat harmless steps forever. Distinct states fix that for Reno and for small N.
* **Spacer** needs no templates and does well on the small relations. On the correct tally, Z3 4.15.4 gave up in some runs and died with a segmentation fault in others, so `run.py` isolates it in its own process.

## Overflow at the edge of the domain

The proofs go through up to these limits, and the next value fails.

* **Raft: `n <= 2^64-2`.** `maybe_update(2^64-1)` evaluates `n + 1`. A checked build panics. A wrapping build sets `matched` to 2^64-1 and leaves `next_idx` at 5.
* **Reno, native harness inputs: `a <= 2^55-1`.** The harness computes `(a/2)*1024`. This limit belongs to our harness.
* **Reno, raw byte counts: all of u64.** With the initial `mss` of 1024 no overflow is reachable.
* **Reno, any `mss` and receive window: `mss <= floor((2^64-1)/3)`.** Beyond it, `3 * self.mss` overflows.

These are facts about the extracted methods in isolation. Whether any upstream caller could pass such values is outside this slice, so they are not reported as upstream bugs.

## Limits

Reno covers only `on_loss` and `on_rto`, not acknowledgments or `set_mss`. The queue and monitor encodings pack two bits per slot into 32 bits, so N stops at 16. Ack, allocation and lock stop at 32. Our tally projection stops at 64 validators with equal weights. Templates were chosen with these models in mind, so success here is weak evidence for unseen models.
