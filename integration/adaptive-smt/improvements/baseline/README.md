# How much SMT speedup survives a strong explicit baseline?

The published models keep a `depth` counter in their state, so BFS visits the
same protocol state again at every depth. This experiment removes the counter,
canonicalizes interchangeable IDs, and compares against the unchanged SMT path.

```sh
python3 integration/adaptive-smt/improvements/baseline/run.py --checkout ../malachite --quick
python3 integration/adaptive-smt/improvements/baseline/run.py --checkout ../malachite
python3 integration/adaptive-smt/improvements/baseline/run.py --report results.csv
```

Run it in a Python environment with `extraction/requirements.txt` installed.
Both of the first two build everything and run the checks below. The full run
also rewrites `results.csv` and the generated tables in this file. It needs no
input. `--quick` writes `quick.csv` and leaves this file alone.

## Variants

| Name | Question answered | What it is |
|---|---|---|
| published, before path fix | bounded | Published programs on the library before 38688b5 |
| published | bounded | The same programs on this branch |
| depth-free, bounded | bounded | Counter reset after each step, `target_max_depth(D+2)` |
| depth-free, fixpoint | **unbounded** | The same without a depth limit |
| flat state, fixpoint | **unbounded** | Raft and Reno only, see below |
| symmetric | either | Also canonicalizes the state after each step |
| SMT | bounded | `hybrid.py`, `extraction/run.py` and `scale_smt.py` workers, one fresh process |

An exhausted fixpoint without a violation also answers the bounded question,
so it competes in the "best explicit" columns. SMT never answers the unbounded
one here. All verdicts hold for the given N or input count only. Explicit runs
rely on Stateright's 64-bit fingerprints not colliding.

`build.rs` includes the three published harnesses as they are. It strips `//!`
lines and makes one path absolute. The wrapper in `src/free.rs` calls the
published `next_state`, so there is no second copy of a transition function.
The tally still runs Malachite's `VoteCount`, built with the debug assertions
it was published with.

**Flat state.** The published Raft and Reno harness clones and hashes an enum
over both components, field by field. `src/native/direct.rs` uses the component
itself as the state and hashes its fields packed into two or three words. It
still calls the extracted upstream methods, but repeats their postconditions.
Callgrind counts for the Raft fixpoint with 2,048 inputs were 992 million
instructions with the enum, 803 million without it, and 555 million after also
packing the hash input. Reno went from 1,759 to 1,281 to 987 million. Layout and
hashing therefore account for close to half of the per-transition work. In a trial, packing
the state of the five small models did not help, so those rows
use the published state.

## The depth limit

The checker numbers initial states 1 and drops a state whose number reaches
`target_max_depth` before checking its property. A state D steps away has
number D+1. So D+1 generates the states at distance D without checking them,
and **D+2 is needed for a bound of D**. It also expands the states at distance
D, one layer more than necessary. The bounded counts below include that layer.

**With more than one thread the limit is not exact.** A thread that runs ahead
can reach a state first by a longer path. The state is then recorded, dropped
early and never revisited by the shorter path. Most four-thread runs of the
allocation model with a limit skipped states (`verify` prints the count). A
violation could be missed this way, so bounded rows use one thread. The
depth-tagged and fixpoint variants stay exact on four, although a reported
counterexample may then not be the shortest.

## Symmetry

An ID here means a responder, a resource, a client or a validator.

* **ack**: each responder owns one bit of the reply mask and of the certificate.
  Collecting sets the chosen bit, freezing copies the mask, and the property
  "certificate is a subset of the replies" is bitwise, so all commute with a
  permutation of the bits.
* **allocation**: each resource owns one bit of each owner's mask. Claims and
  releases touch only the chosen resource, and disjointness is bitwise.
* **lock**: each client owns one bit. Every client may acquire a free lock, and
  "at most one bit set" does not depend on which.
* **malachite**: all validators have unit weight and the tally uses an address
  only for membership. Permuting addresses permutes the oracle in the same way
  and leaves the two weights unchanged.

Queue and monitor positions are ordered, and Raft and Reno model one peer, so
they have no interchangeable IDs. The queue symbols 1, 2 and 3 are interchangeable,
which would divide the state count by up to 6, about one step in N. No variant
uses that. Canonicalization sorts the per-ID bits in the
harness. The checker's own `symmetry_fn` works for DFS only, and the
`temporal::Symmetry` adapter does not forward properties, so neither can drive
these timed runs. The adapter's `audit` is used to check the canonicalizers.
Actions in a symmetric counterexample refer to canonical states. Rerun without
symmetry for a trace that replays on the published model.

## Checks

`verify` runs before every benchmark and stops it on a mismatch. For all eight
models and their mutants, at every depth from 0 until the space is exhausted:

* The states BFS checks equal a plain layered search over the published,
  depth-tagged transitions. A limit of D+1 visits exactly the states of D-1.
* Verdicts and shortest counterexample lengths match the published model. Each
  counterexample replays on it. D+1 misses all eight mutants at their shortest
  length.
* The symmetric run visits exactly the canonical image of the full run, with the
  same verdicts and lengths. `audit` confirms a bisimulation at five IDs for
  normal and mutated models, and rejects two deliberately wrong canonicalizers.
* The fixpoint equals the deepest bounded run on one and on four threads.
* Every transition of the flat Raft and Reno models equals the published one at
  16 and 512 inputs, mutants included.

These are exhaustive at small sizes only. Soundness of the symmetry at larger N
rests on the arguments above. The SMT encodings are the published ones, with
their own differential tests in `engine/verify.py` and `extraction/verify.py`.

## Results

What the tables show:

* **Symmetric models** (ack, allocation, lock, malachite): SMT wins in no cell. Their
  canonical state counts grow polynomially in N.
* **Queue and monitor** store arbitrary data, so their state count grows by about
  four per step in N. SMT wins from the smallest sizes measured here, queue N=9 and
  monitor N=8, and pulls away beyond.
* **Raft and Reno** have few states but quadratically many transitions in the input
  count. At depth 6 the crossover lies between 2,048 and 4,096 inputs. Going to depth 16
  costs SMT time and leaves the fixpoint unchanged, so BFS wins there by more.
* SMT gets neither the symmetry nor the depth-free fixpoint. The same argument
  would allow ordering the IDs in its encoding, and this experiment does not
  measure how much that helps. So a symmetric row compares a reduced explicit
  model with an unreduced SMT one. [`../unbounded`](../unbounded) measures
  unbounded SMT proofs of these models.
* Every SMT time includes about 0.1 s of Python and Z3 startup. A native
  driver would move the crossovers down.

<!-- begin generated -->
Medians of up to 3 runs. Foreign load during a run: median 0.0 CPUs.

| Model | Size/D | published, before path fix | published | published, 4 threads | depth-free, bounded | depth-free, fixpoint | fixpoint, 4 threads | flat state, fixpoint | symmetric, bounded | symmetric, fixpoint | SMT, bounded |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| ack | 4/4 | 2.9 | 3.1 | 3.6 | 3.2 | 3.4 | 3.8 |  | 3.0 | 2.9 | 187.1 |
| ack | 14/14 | 950.1 | 358.5 | 668.1 | 57.7 | 53.6 | 111.2 |  | 2.6 | 3.6 | 371.3 |
| ack | 16/16 |  |  |  | 238.9 | 247.5 | 567.7 |  | 2.6 | 3.3 | 537.8 |
| ack | 16/32 |  |  |  | 270.3 | 287.3 | 512.5 |  | 2.8 | 3.3 | 828.7 |
| allocation | 4/4 | 3.0 | 3.2 | 4.1 | 3.3 | 3.7 | 3.9 |  | 3.7 | 3.5 | 179.1 |
| allocation | 10/10 | 736.8 | 426.7 | 833.1 | 108.0 | 104.0 | 196.8 |  | 2.6 | 3.0 | 303.9 |
| allocation | 12/12 |  |  |  | 1,779.0 | 1,762.0 | 2,064.5 |  | 3.0 | 3.6 | 340.5 |
| queue | 3/4 | 2.9 | 4.6 | 3.9 | 3.6 | 3.4 | 4.3 |  |  |  | 152.2 |
| queue | 7/9 |  |  |  | 14.0 | 14.2 | 20.1 |  |  |  | 153.3 |
| queue | 8/10 |  |  |  | 62.2 | 50.8 | 78.0 |  |  |  | 176.0 |
| queue | 9/11 | 1,189.7 | 905.3 | 654.6 | 336.4 | 341.5 | 281.8 |  |  |  | 201.7 |
| queue | 10/12 |  |  |  | 1,743.1 | 1,726.0 | 1,110.4 |  |  |  | 210.3 |
| queue | 11/13 |  |  |  | 8,867.0 | 8,976.7 | 5,288.9 |  |  |  | 180.9 |
| monitor | 3/4 | 3.0 | 3.2 | 3.9 | 3.2 | 3.1 | 4.2 |  |  |  | 125.4 |
| monitor | 5/7 |  |  |  | 8.2 | 7.7 | 12.0 |  |  |  | 172.9 |
| monitor | 6/8 |  |  |  | 32.7 | 30.3 | 34.3 |  |  |  | 171.5 |
| monitor | 7/9 |  |  |  | 213.9 | 153.2 | 153.9 |  |  |  | 218.3 |
| monitor | 8/10 | 4,321.7 | 3,110.8 | 1,569.1 | 1,408.3 | 1,272.5 | 662.2 |  |  |  | 188.0 |
| monitor | 9/11 |  |  |  | 7,863.7 | 7,860.2 | 3,368.2 |  |  |  | 237.0 |
| lock | 4/4 | 2.7 | 2.8 | 3.5 | 2.9 | 3.2 | 3.4 |  | 3.2 | 2.8 | 139.8 |
| lock | 16/32 | 5.4 | 4.3 | 3.9 | 3.2 | 3.4 | 3.8 |  | 3.1 | 2.8 | 865.4 |
| malachite | 4/4 | 3.6 | 3.6 | 3.6 | 3.1 | 3.0 | 3.9 |  | 3.4 | 3.1 | 121.6 |
| malachite | 10/10 | 1,875.2 | 1,296.3 | 637.8 | 249.4 | 378.6 | 179.4 |  | 3.4 | 4.2 | 268.7 |
| malachite | 12/12 | 24,643.5 | 20,180.9 | 7,817.4 | 3,683.5 | 3,393.7 | 1,771.2 |  | 4.1 | 4.2 | 376.0 |
| raft | 8/6 | 3.3 | 3.4 | 3.8 | 3.5 | 3.3 | 4.0 | 3.3 |  |  | 151.0 |
| raft | 1024/6 | 398.1 | 154.7 | 406.6 | 49.5 | 48.3 | 52.6 | 35.3 |  |  | 155.4 |
| raft | 2048/6 | 1,726.3 | 614.3 | 1,845.4 | 180.4 | 181.8 | 259.1 | 109.0 |  |  | 155.4 |
| raft | 2048/16 |  |  |  | 174.8 | 182.6 | 269.7 | 98.6 |  |  | 300.4 |
| raft | 4096/6 |  |  |  | 687.3 | 694.5 | 1,484.4 | 403.7 |  |  | 141.3 |
| raft | 8192/6 |  |  |  | 2,939.3 | 3,636.9 | 6,256.5 | 1,521.7 |  |  | 149.7 |
| reno | 8/6 | 3.0 | 3.1 | 4.2 | 3.3 | 3.5 | 4.1 | 3.4 |  |  | 244.7 |
| reno | 1024/6 | 691.9 | 229.1 | 595.0 | 78.0 | 90.9 | 83.3 | 44.8 |  |  | 272.4 |
| reno | 2048/6 | 3,129.7 | 984.8 | 2,988.0 | 311.9 | 319.1 | 571.7 | 161.9 |  |  | 267.4 |
| reno | 2048/16 |  |  |  | 351.8 | 311.9 | 489.4 | 189.6 |  |  | 1,595.9 |
| reno | 4096/6 |  |  |  | 1,104.0 | 1,249.2 | 1,996.8 | 773.8 |  |  | 283.7 |
| reno | 8192/6 |  |  |  | 5,046.8 | 4,929.6 | 8,762.4 | 2,422.8 |  |  | 297.6 |

| Model | Size/D | Published states | Bounded states | Bounded transitions | Fixpoint states | Fixpoint transitions | Symmetric states | Symmetric transitions |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| ack | 4/4 | 79 | 32 | 248 | 32 | 256 | 10 | 80 |
| ack | 14/14 | 245,759 | 32,768 | 917,476 | 32,768 | 917,504 | 30 | 840 |
| ack | 16/16 |  | 131,072 | 4,194,272 | 131,072 | 4,194,304 | 34 | 1,088 |
| ack | 16/32 |  | 131,072 | 4,194,304 | 131,072 | 4,194,304 | 34 | 1,088 |
| allocation | 4/4 | 189 | 81 | 972 | 81 | 972 | 15 | 180 |
| allocation | 10/10 | 255,879 | 59,049 | 1,771,470 | 59,049 | 1,771,470 | 66 | 1,980 |
| allocation | 12/12 |  | 531,441 | 19,131,876 | 531,441 | 19,131,876 | 91 | 3,276 |
| queue | 3/4 | 149 | 64 | 512 | 64 | 512 |  |  |
| queue | 7/9 |  | 16,384 | 131,072 | 16,384 | 131,072 |  |  |
| queue | 8/10 |  | 65,536 | 524,288 | 65,536 | 524,288 |  |  |
| queue | 9/11 | 873,813 | 262,144 | 2,097,152 | 262,144 | 2,097,152 |  |  |
| queue | 10/12 |  | 1,048,576 | 8,388,608 | 1,048,576 | 8,388,608 |  |  |
| queue | 11/13 |  | 4,194,304 | 33,554,432 | 4,194,304 | 33,554,432 |  |  |
| monitor | 3/4 | 761 | 448 | 2,816 | 448 | 2,816 |  |  |
| monitor | 5/7 |  | 9,216 | 53,248 | 9,216 | 53,248 |  |  |
| monitor | 6/8 |  | 40,960 | 229,376 | 40,960 | 229,376 |  |  |
| monitor | 7/9 |  | 180,224 | 983,040 | 180,224 | 983,040 |  |  |
| monitor | 8/10 | 2,330,169 | 786,432 | 4,194,304 | 786,432 | 4,194,304 |  |  |
| monitor | 9/11 |  | 3,407,872 | 17,825,792 | 3,407,872 | 17,825,792 |  |  |
| lock | 4/4 | 20 | 5 | 36 | 5 | 36 | 2 | 12 |
| lock | 16/32 | 544 | 17 | 528 | 17 | 528 | 2 | 48 |
| malachite | 4/4 | 185 | 81 | 648 | 81 | 648 | 15 | 120 |
| malachite | 10/10 | 255,869 | 59,049 | 1,180,980 | 59,049 | 1,180,980 | 66 | 1,320 |
| malachite | 12/12 | 2,657,193 | 531,441 | 12,754,584 | 531,441 | 12,754,584 | 91 | 2,184 |
| raft | 8/6 | 31 | 5 | 40 | 5 | 40 |  |  |
| raft | 1024/6 | 6,127 | 1,021 | 1,045,504 | 1,021 | 1,045,504 |  |  |
| raft | 2048/6 | 12,271 | 2,045 | 4,188,160 | 2,045 | 4,188,160 |  |  |
| raft | 2048/16 |  | 2,045 | 4,188,160 | 2,045 | 4,188,160 |  |  |
| raft | 4096/6 |  | 4,093 | 16,764,928 | 4,093 | 16,764,928 |  |  |
| raft | 8192/6 |  | 8,189 | 67,084,288 | 8,189 | 67,084,288 |  |  |
| reno | 8/6 | 18 | 4 | 32 | 4 | 32 |  |  |
| reno | 1024/6 | 8,637 | 1,525 | 1,561,600 | 1,525 | 1,561,600 |  |  |
| reno | 2048/6 | 17,341 | 3,061 | 6,268,928 | 3,061 | 6,268,928 |  |  |
| reno | 2048/16 |  | 3,061 | 6,268,928 | 3,061 | 6,268,928 |  |  |
| reno | 4096/6 |  | 6,133 | 25,120,768 | 6,133 | 25,120,768 |  |  |
| reno | 8192/6 |  | 12,277 | 100,573,184 | 12,277 | 100,573,184 |  |  |

| Model | Size/D | Published speedup | Remeasured, published BFS | Against best on 1 thread | which is | Against best on up to 4 threads | which is |
|---|---|---:|---:|---:|---:|---:|---:|
| ack | 4/4 | 0.01x | 0.02x | 0.02x | symmetric, fixpoint | 0.02x | symmetric, fixpoint |
| ack | 14/14 | 2.57x | 0.97x | 0.01x | symmetric, bounded | 0.01x | symmetric, bounded |
| ack | 16/16 |  |  | 0.00x | symmetric, bounded | 0.00x | symmetric, bounded |
| ack | 16/32 |  |  | 0.00x | symmetric, bounded | 0.00x | symmetric, bounded |
| allocation | 4/4 | 0.02x | 0.02x | 0.02x | published | 0.02x | published |
| allocation | 10/10 | 3.53x | 1.40x | 0.01x | symmetric, bounded | 0.01x | symmetric, bounded |
| allocation | 12/12 |  |  | 0.01x | symmetric, bounded | 0.01x | symmetric, bounded |
| queue | 3/4 | 0.03x | 0.03x | 0.02x | depth-free, fixpoint | 0.02x | depth-free, fixpoint |
| queue | 7/9 |  |  | 0.09x | depth-free, bounded | 0.09x | depth-free, bounded |
| queue | 8/10 |  |  | 0.29x | depth-free, fixpoint | 0.29x | depth-free, fixpoint |
| queue | 9/11 | 8.86x | 4.49x | 1.67x | depth-free, bounded | 1.40x | fixpoint, 4 threads |
| queue | 10/12 |  |  | 8.21x | depth-free, fixpoint | 5.28x | fixpoint, 4 threads |
| queue | 11/13 |  |  | 49.01x | depth-free, bounded | 29.23x | fixpoint, 4 threads |
| monitor | 3/4 | 0.02x | 0.03x | 0.02x | depth-free, fixpoint | 0.02x | depth-free, fixpoint |
| monitor | 5/7 |  |  | 0.04x | depth-free, fixpoint | 0.04x | depth-free, fixpoint |
| monitor | 6/8 |  |  | 0.18x | depth-free, fixpoint | 0.18x | depth-free, fixpoint |
| monitor | 7/9 |  |  | 0.70x | depth-free, fixpoint | 0.70x | depth-free, fixpoint |
| monitor | 8/10 | 23.47x | 16.54x | 6.77x | depth-free, fixpoint | 3.52x | fixpoint, 4 threads |
| monitor | 9/11 |  |  | 33.17x | depth-free, fixpoint | 14.21x | fixpoint, 4 threads |
| lock | 4/4 | 0.02x | 0.02x | 0.02x | published | 0.02x | published |
| lock | 16/32 | 0.01x | 0.00x | 0.00x | symmetric, fixpoint | 0.00x | symmetric, fixpoint |
| malachite | 4/4 | 0.02x | 0.03x | 0.02x | depth-free, fixpoint | 0.02x | depth-free, fixpoint |
| malachite | 10/10 | 5.56x | 4.82x | 0.01x | symmetric, bounded | 0.01x | symmetric, bounded |
| malachite | 12/12 | 48.41x | 53.68x | 0.01x | symmetric, bounded | 0.01x | symmetric, bounded |
| raft | 8/6 | 0.01x | 0.02x | 0.02x | flat state, fixpoint | 0.02x | flat state, fixpoint |
| raft | 1024/6 | 2.61x | 1.00x | 0.23x | flat state, fixpoint | 0.23x | flat state, fixpoint |
| raft | 2048/6 | 6.22x | 3.95x | 0.70x | flat state, fixpoint | 0.70x | flat state, fixpoint |
| raft | 2048/16 |  |  | 0.33x | flat state, fixpoint | 0.33x | flat state, fixpoint |
| raft | 4096/6 |  |  | 2.86x | flat state, fixpoint | 2.86x | flat state, fixpoint |
| raft | 8192/6 |  |  | 10.17x | flat state, fixpoint | 10.17x | flat state, fixpoint |
| reno | 8/6 | 0.01x | 0.01x | 0.01x | published | 0.01x | published |
| reno | 1024/6 | 2.02x | 0.84x | 0.16x | flat state, fixpoint | 0.16x | flat state, fixpoint |
| reno | 2048/6 | 7.54x | 3.68x | 0.61x | flat state, fixpoint | 0.61x | flat state, fixpoint |
| reno | 2048/16 |  |  | 0.12x | flat state, fixpoint | 0.12x | flat state, fixpoint |
| reno | 4096/6 |  |  | 2.73x | flat state, fixpoint | 2.73x | flat state, fixpoint |
| reno | 8192/6 |  |  | 8.14x | flat state, fixpoint | 8.14x | flat state, fixpoint |

| Model | Cells measured | SMT beats every 1-thread variant at | SMT beats every variant at |
|---|---|---:|---:|
| ack | 4/4, 14/14, 16/16, 16/32 | none | none |
| allocation | 4/4, 10/10, 12/12 | none | none |
| queue | 3/4, 7/9, 8/10, 9/11, 10/12, 11/13 | 9/11, 10/12, 11/13 | 9/11, 10/12, 11/13 |
| monitor | 3/4, 5/7, 6/8, 7/9, 8/10, 9/11 | 8/10, 9/11 | 8/10, 9/11 |
| lock | 4/4, 16/32 | none | none |
| malachite | 4/4, 10/10, 12/12 | none | none |
| raft | 8/6, 1024/6, 2048/6, 2048/16, 4096/6, 8192/6 | 4096/6, 8192/6 | 4096/6, 8192/6 |
| reno | 8/6, 1024/6, 2048/6, 2048/16, 4096/6, 8192/6 | 4096/6, 8192/6 | 4096/6, 8192/6 |

| Cell | Method | Callgrind guest instructions (millions) |
|---|---|---:|
| queue 9/11 | published | 1,812 |
| queue 9/11 | depth-free, fixpoint | 773 |
| queue 9/11 | SMT, bounded | 659 |
| raft 2048/6 | published | 4,646 |
| raft 2048/6 | depth-free, fixpoint | 992 |
| raft 2048/6 | flat state, fixpoint | 555 |
| raft 2048/6 | SMT, bounded | 532 |
| reno 2048/6 | published | 7,822 |
| reno 2048/6 | depth-free, fixpoint | 1,759 |
| reno 2048/6 | flat state, fixpoint | 987 |
| reno 2048/6 | SMT, bounded | 1,423 |
<!-- end generated -->
