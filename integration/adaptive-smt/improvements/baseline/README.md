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

What to look for when the tables are regenerated:

* Symmetric models (ack, allocation, lock, malachite) should show no cell where
  SMT wins. Their canonical state counts grow polynomially in N.
* Queue and monitor store arbitrary data, so their state count grows by about
  four per step in N. SMT should overtake here at some N, and pull away beyond.
* Raft and Reno have few states but quadratically many transitions in the input
  count. The crossover sits near the published 2,048 inputs or above it.
  Increasing the depth costs SMT time and leaves the fixpoint unchanged.
* SMT gets neither the symmetry nor the depth-free fixpoint. The same argument
  would allow ordering the IDs in its encoding, and this experiment does not
  measure how much that helps. So a symmetric row compares a reduced explicit
  model with an unreduced SMT one. [`../unbounded`](../unbounded) measures
  unbounded SMT proofs of these models.
* Every SMT time includes about 0.1 s of Python and Z3 startup. A native
  driver would move the crossovers down.

<!-- begin generated -->
Not measured on an idle machine yet. Run the full command.
<!-- end generated -->
