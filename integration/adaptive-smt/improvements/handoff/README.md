# Handing work from explicit exploration to SMT

Two experiments. **A** passes a breadth-first search (BFS) frontier to bounded model checking (BMC). **B** enumerates the reachable control states of a hardware design and gives them to an SMT proof as a lemma, after the solver has certified it.

```sh
python3 run.py            # build, tests, full measurement, rewrites the results section below
python3 run.py --quick    # build, tests, small measurement, prints tables, leaves this file alone
python3 run.py --no-abc   # skip ABC, whose first build takes 10 minutes or more
```

Needs Linux, Rust, Python 3.10+, a C++ compiler and network access on the first run. If the packages in `requirements.txt` are missing, `run.py` makes its own environment under `target/handoff/`.

## What to look for

These lines were checked against the full run recorded below. If you regenerate the tables and they disagree, believe the tables.

* **A: no benefit found.** On these models the first steps of BMC are its cheapest, while a concrete frontier grows quickly and brings its own cost. A hand-off beat the best single engine in 1 of 5 cells, by about 6% (queue, 151 ms against 160 ms).
* **A: encoding matters.** With thousands of frontier states a plain disjunction costs about twice a table lookup (allocation at k=3, Reno at k=1). With few states they are close.
* **B: the lemma turns a failing induction into a proof at k=1** on the FIFO, arbiter and pipeline, where plain k-induction cannot succeed at any k because the design can idle forever in an unreachable state. Without stalls the arbiter is provable either way, and the lemma only lowers k from burst length + 1 to 1. These k values do not depend on timing.
* **B: PDR often finds the same facts unaided.** ABC's PDR proves the arbiter and the credit counter faster. The lemma wins every FIFO and pipeline cell, 12 of 17 in all. The margin is largest with wide data, where PDR often timed out.
* **B: no help when the invariant involves data.** On the credit counter the lemma is certified and useless, and PDR needs one clause.
* **B: nothing for BMC from reset.** The lemma is already implied there. It made 5 of 6 cells slower and one 9% faster.
* **B: the limits differ by form.** The raw list grows with the reachable set and stalls on long pipelines. The cubes are compact there but slow to derive for the FIFO, whose tracked slot relates three pointers.

## Results

<!-- results:begin -->
### Head to head, computed from the CSVs

* Of 5 hand-off cells, cells where some hand-off beats the best single engine: 1 (queue n=10 D=12)
* Cells where some hand-off beats SMT from scratch: 3 (allocation n=10 D=10; queue n=10 D=12; reno n=2048 D=6)
* Of 17 proof cells, plain k-induction proves 2 (arbiter N=8 W=32 STALL=0; arbiter N=8 W=32 STALL=0 BL=16). Adding the lemma proves 16
* Lemma faster than every PDR run (spacer, spacer-bits, pdr): 12 (fifo N=4 W=32; fifo N=8 W=32; fifo N=16 W=32; pipe N=2 W=32; pipe N=4 W=32; pipe N=8 W=32; fifo N=8 W=1; fifo N=8 W=8; fifo N=8 W=128; fifo N=16 W=1; pipe N=4 W=4; pipe N=8 W=4)
* Some PDR faster than the lemma: 5 (arbiter N=4 W=32; arbiter N=32 W=32; arbiter N=8 W=32 STALL=0; arbiter N=8 W=32 STALL=0 BL=16; credit N=4 W=32)
* Of 6 bounded cells, the lemma speeds up: 1 (pipe N=4 W=16 D=8)

### A. Frontier hand-off

| ms, median | BFS to D | layered BFS to D | BFS fixpoint | race | or k=0 | or k=1 | table k=1 | box k=1 | or k=2 | table k=2 | box k=2 | or k=3 | table k=3 | box k=3 | visited-table k=2 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| allocation n=10 D=10 | 89 | 80 | 92 | 135 | 238 | 238 | 230 | 211 | 282 | 250 | 290 | 649 | 342 | 629 | 250 |
| allocation n=13 D=13 | 5656 | 5156 | 5584 | 380 | 275 | 279 | 332 | 316 | 376 | 320 | 333 | 1209 | 613 | 917 | 319 |
| queue n=10 D=12 | 1580 | 1417 | 1669 | 257 | 160 | 164 | 157 | 155 | 159 | 163 | 156 | 174 | 151 | 163 | 167 |
| raft n=2048 D=6 | 133 | 144 | 122 | 177 | 135 | 503 | 344 | 141 | 194 | 206 | 201 | 198 | 215 | 202 | 264 |
| reno n=2048 D=6 | 183 | 278 | 180 | 272 | 451 | 1655 | 655 | 392 | 994 | 546 | 432 | 351 | 345 | 340 | 896 |

### B1. Unbounded proof

| ms, median | plain | raw | cubes | spacer | spacer-bits | pdr |
|---|---:|---:|---:|---:|---:|---:|
| fifo N=4 W=32 | timeout | 229 (k=1) | 577 (k=1) | timeout | timeout | 1775 |
| fifo N=8 W=32 | timeout | 550 (k=1) | 5204 (k=1) | timeout | timeout | timeout |
| fifo N=16 W=32 | timeout | 5053 (k=1) | timeout | timeout | timeout | timeout |
| arbiter N=4 W=32 | open at k=20 | 199 (k=1) | 199 (k=1) | 321 | 745 | 45 |
| arbiter N=32 W=32 | timeout | 477 (k=1) | 1002 (k=1) | crash | 8240 | 249 |
| arbiter N=8 W=32 STALL=0 | 362 (k=5) | 201 (k=1) | 269 (k=1) | crash | 990 | 79 |
| arbiter N=8 W=32 STALL=0 BL=16 | 10292 (k=17) | 226 (k=1) | 279 (k=1) | crash | 962 | 73 |
| pipe N=2 W=32 | timeout | 376 (k=1) | 512 (k=1) | 1762 | timeout | 20867 |
| pipe N=4 W=32 | timeout | 1390 (k=1) | 2672 (k=1) | 22965 | timeout | timeout |
| pipe N=8 W=32 | timeout | timeout | 18106 (k=1) | timeout | timeout | timeout |
| credit N=4 W=32 | open at k=20 | open at k=20 | open at k=20 | 145 | 152 | 32 |
| fifo N=8 W=1 | timeout | 414 (k=1) | 2442 (k=1) | timeout | timeout | 708 |
| fifo N=8 W=8 | timeout | 417 (k=1) | 3255 (k=1) | timeout | timeout | 4314 |
| fifo N=8 W=128 | timeout | 1323 (k=1) | 18634 (k=1) | timeout | timeout | timeout |
| fifo N=16 W=1 | timeout | 6471 (k=1) | timeout | timeout | timeout | timeout |
| pipe N=4 W=4 | timeout | 358 (k=1) | 345 (k=1) | 8044 | timeout | 426 |
| pipe N=8 W=4 | timeout | 17859 (k=1) | 671 (k=1) | timeout | timeout | 2179 |

Lemma cost inside those totals (last run):

| Design | Lemma | Control states | Clauses | Explore ms | Derive ms | Certify ms |
|---|---|---:|---:|---:|---:|---:|
| fifo N=4 W=32 | raw | 60 of 2^14 | list | 46 | 0 | 21 |
| fifo N=4 W=32 | cubes | 60 of 2^14 | 53 | 39 | 284 | 18 |
| fifo N=8 W=32 | raw | 360 of 2^26 | list | 61 | 0 | 312 |
| fifo N=8 W=32 | cubes | 360 of 2^26 | 236 | 58 | 4590 | 111 |
| fifo N=16 W=32 | raw | 2448 of 2^50 | list | 66 | 0 | 3578 |
| arbiter N=4 W=32 | raw | 36 of 2^10 | list | 47 | 0 | 18 |
| arbiter N=4 W=32 | cubes | 36 of 2^10 | 21 | 57 | 33 | 12 |
| arbiter N=32 W=32 | raw | 288 of 2^41 | list | 47 | 0 | 125 |
| arbiter N=32 W=32 | cubes | 288 of 2^41 | 691 | 66 | 444 | 203 |
| arbiter N=8 W=32 STALL=0 | raw | 48 of 2^15 | list | 50 | 0 | 21 |
| arbiter N=8 W=32 STALL=0 | cubes | 48 of 2^15 | 63 | 46 | 45 | 21 |
| arbiter N=8 W=32 STALL=0 BL=16 | raw | 144 of 2^17 | list | 67 | 0 | 43 |
| arbiter N=8 W=32 STALL=0 BL=16 | cubes | 144 of 2^17 | 65 | 53 | 60 | 22 |
| pipe N=2 W=32 | raw | 24 of 2^9 | list | 53 | 0 | 22 |
| pipe N=2 W=32 | cubes | 24 of 2^9 | 20 | 72 | 183 | 17 |
| pipe N=4 W=32 | raw | 240 of 2^17 | list | 67 | 0 | 111 |
| pipe N=4 W=32 | cubes | 240 of 2^17 | 64 | 68 | 1260 | 30 |
| pipe N=8 W=32 | cubes | 11520 of 2^33 | 224 | 85 | 8523 | 168 |
| credit N=4 W=32 | raw | 8 of 2^5 | list | 55 | 0 | 13 |
| credit N=4 W=32 | cubes | 8 of 2^5 | 6 | 47 | 983 | 4 |
| fifo N=8 W=1 | raw | 360 of 2^26 | list | 51 | 0 | 158 |
| fifo N=8 W=1 | cubes | 360 of 2^26 | 231 | 46 | 2088 | 144 |
| fifo N=8 W=8 | raw | 360 of 2^26 | list | 49 | 0 | 143 |
| fifo N=8 W=8 | cubes | 360 of 2^26 | 235 | 47 | 2885 | 115 |
| fifo N=8 W=128 | raw | 360 of 2^26 | list | 51 | 0 | 122 |
| fifo N=8 W=128 | cubes | 360 of 2^26 | 229 | 43 | 17144 | 120 |
| fifo N=16 W=1 | raw | 2448 of 2^50 | list | 57 | 0 | 5629 |
| pipe N=4 W=4 | raw | 240 of 2^17 | list | 55 | 0 | 97 |
| pipe N=4 W=4 | cubes | 240 of 2^17 | 64 | 72 | 64 | 31 |
| pipe N=8 W=4 | raw | 11520 of 2^33 | list | 86 | 1 | 14975 |
| pipe N=8 W=4 | cubes | 11520 of 2^33 | 224 | 92 | 157 | 95 |

### B2. Bounded check from reset

| ms, median | plain | raw | cubes |
|---|---:|---:|---:|
| fifo N=8 W=32 D=10 | 5609 | 8650 | 12024 |
| arbiter N=8 W=32 D=20 | 16789 | 23288 | 18034 |
| pipe N=4 W=16 D=8 | 4810 | 5019 | 4401 |
| fifo N=8 W=32 D=12 buggy | 2965 | 4645 | 4085 |
| arbiter N=8 W=32 D=12 buggy | 573 | 1048 | 690 |
| pipe N=6 W=32 D=12 buggy | 3728 | timeout | 4791 |

Other processes used more than 10% of a core (at least 40 ms) in 0 of 633 timed runs. Shorter disturbances do not show.
<!-- results:end -->

Medians of 5 runs in A and 3 in B, whole process including Python and Z3 start-up, except the BFS rows and ABC `pdr`, which are called directly. A method that fails its first run is not repeated. `[2/3 ok]` marks a median that leaves out failed runs, and such cells do not count in the comparisons. B includes exploration, derivation and certification, and excludes compiling Verilog (for all methods alike). `open at k=20` means k-induction gave up at that k. `crash` means the process died, which Z3's word-level Spacer does on some arbiters.

## A. Frontier hand-off

BFS closes every state within k steps, then Z3 starts from the states at distance exactly k and covers steps k+1 to D.

**Why this is exact.** Take a bad state whose shortest path has m <= D steps. If m <= k, BFS reached it and checked it. Otherwise that path passes through a state at distance exactly k, because a prefix of a shortest path is shortest, and D-k steps from there are enough. If no state is at distance k, BFS has reached a fixpoint and the result is unbounded.

Stateright's `target_max_depth(d)` skips the property check on states at depth d and counts the initial state as depth 1. A bound of D steps therefore needs D+2, which also generates distance D+1 without checking it. `layered BFS` is our own loop without that extra work. It checks every state at distances 0 to k, including the frontier itself.

| Encoding | Frontier as | Exact? |
|---|---|---|
| `or` | One conjunction per state | Yes |
| `table` | Symbolic index into shared if-then-else trees | Yes |
| `box` | Constant bits and unsigned bounds per field | No, too large. A counterexample whose start BFS never listed is discarded, and the exact formula is added |
| `visited-table` | Table of all states within k steps | Yes, and redundant |

The models are the existing [allocation, queue](../../engine/main.rs) and [extracted Raft and Reno](../../extraction/), with the depth counter removed from the state. A `BOUNDED_SAFE` verdict covers D steps and the stated n. Raft and Reno inputs range over 0..n.

## B. Control reachability as a lemma

The designs are **RTL we wrote for this experiment**, in Verilog, compiled by yosys to BTOR2 for Z3 and to AIGER for ABC. They are small and are not production code. N is the number of slots, masters, stages or ring positions, and W the data width.

| Design | Redundant control | Property |
|---|---|---|
| [fifo](rtl/fifo.v) | One-hot write, read and tracked-slot pointers | A marked word stays intact and is delivered intact |
| [arbiter](rtl/arbiter.v) | Owner in one-hot and in binary, burst counter | Both data muxes deliver the same word |
| [pipe](rtl/pipe.v) | Valid and tag bits of skid buffers | A marked token has the right value at every stage |
| [credit](rtl/credit.v) | One-hot ring and a cached `credits != 0` flag | Never send without credit. A negative control |

1. **Explore.** Keep only the control registers. Every net that does not depend on them becomes a free input, so the result can only be too large. Where to cut matters: freeing `onehot(pick)` and `pick` separately lost the arbiter invariant, so a function of one narrower net is cut at that net.
2. **Derive.** `raw` lists all reachable control states. `cubes` starts from every one- or two-literal cube with no reachable state in it. It then adds larger ones as the solver hits unreachable states, shrinking each against the explicit list.
3. **Certify.** A fresh solver checks that reset satisfies the lemma and that the complete transition relation, data included, preserves it. Nothing in step 1 or 2 is trusted. If this fails the run stops with `LEMMA_REJECTED`.
4. **Use.** k-induction assumes the lemma in its first state. BMC adds it at every step.

`PROVED` is unbounded in time, for the given N and W, from the register reset values. Data registers start arbitrary. A reset input is not modelled.

The baselines are plain k-induction up to 20, Z3 Spacer in word-level and bit-blasted form, and ABC `pdr` at a pinned commit. All Z3 methods query assertions one at a time. On two cells we tried five other ABC settings and none changed the picture.

## Checks

`test.py` runs on every `run.py` call.

* **Frontier.** Equal to the distances in the full action tree of the original binaries. Each mutant's violation is first seen at its exact depth by both BFS versions.
* **Hand-off.** All solutions of "start, one step" equal the native triples for `or` and `table`, and contain them for `box`. Each mutant is found for every k and encoding, and replayed in Rust.
* **Hardware.** Simulators written separately from the Verilog match the Z3 transition terms on every input in every reachable state of the smallest scope, and on random states of a larger one.
* **Bugs.** Each design's buggy variant is found with and without the lemma and by ABC, at the same cycle. The witness replays in the simulator.
* **Wrong lemmas.** Removing one visited state makes the raw list fail certification every time. The cube form is rejected too, unless the cubes never mention that state and so remain true. One uncertified set, which forgets that the FIFO can be full, hides a real bug from BMC. Certification rejects it.

## Limits

* Four small designs chosen by us, three of them because control redundancy matters. They show where the effect exists, not how common it is.
* The FIFO only moves data, so a data-independence argument could reduce it to a narrow width, where PDR does better. Compare the W=1 rows.
* The control registers are named by hand. A poor choice costs time, never soundness.
* Reachability-based strengthening of induction is an established idea in hardware verification. We did not survey it and claim no novelty.
* We did not try simple-path constraints, giving the lemma to PDR, or other solvers.
