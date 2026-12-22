# Handing work from explicit exploration to SMT

Two experiments. **A** passes a breadth-first search (BFS) frontier to bounded model checking (BMC). **B** enumerates the reachable control states of a hardware design and gives them to an SMT proof as a lemma, after the solver has certified it.

```sh
python3 run.py            # build, tests, full measurement, rewrites the results section below
python3 run.py --quick    # build, tests, small measurement, prints tables, leaves this file alone
python3 run.py --no-abc   # skip ABC, whose first build takes 10 minutes or more
```

Needs Linux, Rust, Python 3.10+, a C++ compiler and network access on the first run. If the packages in `requirements.txt` are missing, `run.py` makes its own environment under `target/handoff/`.

## What to look for

These are the readings from development runs on a busy machine. The section marked "computed" below is regenerated from the CSVs. **If it disagrees with a line here, believe the table.**

* **A: no benefit found.** On these models the first steps of BMC are its cheapest, while a concrete frontier grows quickly and brings its own cost. Check: the hand-off beats the best single engine in few or no cells, by no more than timing noise.
* **A: encoding matters.** With thousands of states a plain disjunction is the slowest exact encoding and can time out. A table lookup is cheaper. Check: compare `or`, `table` and `box` at k=3.
* **B: the lemma turns a failing induction into a proof at k=1** on the FIFO, arbiter and pipeline, where plain k-induction cannot succeed at any k because the design can idle forever in an unreachable state. Without stalls the arbiter is provable either way, and the lemma only lowers k from burst length + 1 to 1. These k values do not depend on timing.
* **B: PDR often finds the same facts unaided.** ABC's PDR proves the arbiter and the credit counter faster. The lemma wins when wide data and many control combinations meet, as in the wider FIFO and pipeline cells. Check: the two PDR lines in the computed list.
* **B: no help when the invariant involves data.** On the credit counter the lemma is certified and useless, and PDR needs one clause.
* **B: nothing for BMC from reset.** The lemma is already implied there, so it adds cost.
* **B: the limits differ by form.** The raw list grows with the reachable set and stalls on long pipelines. The cubes are compact there but slow to derive for the FIFO, whose tracked slot relates three pointers.

## Results

<!-- results:begin -->
Not measured yet on an idle machine. Run `python3 run.py`.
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
