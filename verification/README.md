# Proofs of the serial checker

What is proved, what is not and what must be trusted is in [the guide](../docs/temporal/verified.md). This file is the
ledger. It lets someone else continue.

| Path | Purpose |
|---|---|
| `extract/`, `extract.sh` | Crate around `src/temporal/kernel.rs`, and its translation by Charon and Aeneas |
| `lean/Kernel.lean` | The translation. Generated, never edited |
| `lean/Proofs/Spec.lean` | What the theorems mean |
| `lean/Proofs/Main.lean` | The theorems |
| `lean/Proofs/Sanity.lean` | Their hypotheses can be met |
| `lean/Proofs/Audit.lean`, `lean/audit.expected` | Pinned statements and axioms |
| `check.sh`, `controls.sh`, `controls.txt` | Recheck everything, and require that broken kernels are rejected |

## Pins

| | |
|---|---|
| Base of this work | `745fecb263f17a43e65a6902ce5256d5dda312f0` on `temporal` |
| Aeneas | release `nightly-2026.12.24-e70d34e`, digest in `extract.sh`. Includes Charon `bea3fcc27f625ee05ffe2a1acd1d761e8d2f32b9`, which uses Rust `nightly-2026-11-25` |
| Lean, Mathlib | 4.36.0, `v4.36.0` at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |

## State

@@STATE@@

## Open

1. **Decisiveness.** `Internal` is not proved unreachable, and `Stopped` is not proved to need an interruption or a limit. Both are
   inconclusive, so soundness does not depend on this. Needed: an accepting component yields a violating run (the converse of `Tableau.lean` and
   `Accept.lean`), `tour` finds every goal, and the trace stays under `CAP`.
2. **`lower.rs` and exploration.** Not translated. `Graph::explore` is generic over `Model` and uses `HashMap` and trait objects,
   which Aeneas does not support.
3. **`check_parallel`** with several workers, and every search outside serial LTL with fairness.

## Working on the proofs

* `lake build Proofs.Accept` checks one file and what it needs. All of `Proofs` takes a few minutes, Mathlib excluded.
* Without access to `static.rust-lang.org` the translation cannot run locally. Push instead. The extraction job uploads the fresh `Kernel.lean`
  and prints it to the log if the committed one is stale.
* Aeneas rejects closures, iterators, `Vec::pop` and structs that hold borrows in loops. Loops are `while` with counters for this reason.
