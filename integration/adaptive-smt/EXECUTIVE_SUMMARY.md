# Executive summary: can an SMT solver speed up Stateright?

**Verdict: a partial success.** The SMT solver Z3 is clearly faster on some kinds of model, and it can prove properties at any depth.
But our original headline speedup did not survive a fair comparison, and the main research idea, mixing the two methods inside one model, gained little.

## The question

Stateright checks a protocol by visiting every reachable state (breadth-first search, BFS). An SMT solver instead treats
many states at once as one logical formula. We asked when that is faster, and whether combining the two beats either alone.

## Comparative results

How many times faster SMT is than BFS. **Below 1x, BFS is faster.**

| Case | Original claim | Fair BFS, original SMT | Fair BFS, improved SMT | Winner now |
|---|---:|---:|---:|---|
| Malachite vote tally, 12 validators | 48x | 0.01x | not measured | **BFS**, by about 90x |
| Raft progress tracking, 2,048 inputs | 6.2x | 0.70x | 5.1x | **SMT** |
| TCP Reno, 2,048 inputs | 7.5x | 0.61x | 3.5x | **SMT** |
| Raft progress tracking, 4,096 inputs | not measured | 2.9x | 18x | **SMT** |
| TCP Reno, 4,096 inputs | not measured | 2.7x | 11x | **SMT** |
| FIFO queue, size 9 | 8.9x | 1.7x | 19x | **SMT** |

* **Original claim:** the BFS models counted steps inside each state, so BFS repeated the same work at every depth.
* **Fair BFS:** the fastest single-threaded BFS we built, without that counter. Malachite also treats interchangeable validators as one.
* **Original SMT** is driven from Python. **Improved SMT** runs Z3 inside Rust, which cuts startup from about 150 ms to 15 ms, with a better encoding.
* The improved column divides times from two experiments on the same machine. Its encoding was chosen on some of these cases, so it is somewhat optimistic.
* SMT checked a fixed number of steps here. BFS covered every depth.

## What succeeded and what did not

| Idea | Outcome | Evidence |
|---|---|---|
| Use SMT when each step has many possible inputs | **Success** | Wins on Raft and Reno from 512 to 1,024 inputs, and its lead grows with size |
| Prove safety at any depth | **Success** | All eight models proved at the sizes tested. Raft takes about 0.15 s even with inputs up to 2^64-2 |
| Use state exploration to help SMT prove hardware designs | **Promising** | Proved 16 of 17 cases, against 2 for standard induction. An established method (PDR) was faster on 5. Small designs we wrote |
| Translate real Rust to SMT automatically | **Partial** | 31 of 36 targeted methods, but 33 of 77 in other code |
| Use SMT on symmetric models such as vote counting | **Failed** | BFS with symmetry wins on all four such models |
| Split one model between explicit and symbolic state | **Little gain** | At best 1.4x over the better single method. Searching for the split cost more than it saved |
| Mix both methods on a larger Raft model | **No gain** | One ordinary SMT proof did as well as any mix |
| Predict which method to run | **Barely needed** | With a spare core, starting both at once is as fast |

## Recommendation

1. Do not quote the original 8x, 48x or 67x figures. Use the table above, with its notes.
2. Build Z3 into Stateright as a second engine that runs alongside BFS.
3. Do not base a paper on choosing the explicit/symbolic split online. Automatic choice of encoding and automatic discovery
   of invariants look more promising. We have not yet tested either as a research contribution or surveyed prior work.

## Confidence

* Benchmarks ran one at a time on an idle 4-core machine. All recorded data is on this branch.
* SMT models were tested against the Rust code and caught every deliberately planted bug. They are not formally proved equivalent.
* The models are few and mostly small. SMT received no symmetry reduction, which might help it on the vote tally.

**More detail:** [all eight experiments](improvements/README.md) · [fair baselines](improvements/baseline/README.md) ·
[Z3 inside Rust](improvements/native/README.md) · [original study](README.md)
