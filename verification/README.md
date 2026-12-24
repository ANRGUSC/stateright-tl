# Proofs of the serial checker

What is proved, what is not and what must be trusted is in [the guide](../docs/temporal/verified.md). This file is the
ledger. It lets someone else continue.
See the [branching-time proof map](BRANCHING.md) for CTL and fair CTL* verification, certificate commands and measurements.


| Path | Purpose |
|---|---|
| `extract/`, `extract.sh` | Crate around `src/temporal/kernel.rs`, and its translation by Charon and Aeneas |
| `lean/Kernel.lean` | The translation. Generated, never edited |
| `lean/Proofs/Spec.lean` | What the theorems mean |
| `lean/Proofs/Main.lean` | The theorems |
| `lean/Proofs/Sanity.lean` | Their hypotheses can be met |
| `lean/Proofs/Audit.lean`, `lean/audit.expected` | Pinned statements and axioms |
| `check.sh`, `shipped.py`, `controls.sh`, `controls.txt` | Recheck everything, and require that broken kernels are rejected |

## Pins

| | |
|---|---|
| Base of this work | `745fecb263f17a43e65a6902ce5256d5dda312f0` on `temporal` |
| Aeneas | release `nightly-2026.12.24-e70d34e`, digest in `extract.sh`. Includes Charon `bea3fcc27f625ee05ffe2a1acd1d761e8d2f32b9`, which uses Rust `nightly-2026-11-25` |
| Lean, Mathlib | 4.36.0, `v4.36.0` at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |

## State

Revisions are on `verify/lean-rust-ltl`. Later commits that only touch documents are not listed.

| Milestone | Revision | Outcome |
|---|---|---|
| Kernel extracted, theorems proved, wired into `Graph::check` | `ad8b7f6` | CI green |
| `kernel.rs` changed without a new translation | `48ae2e8`, `4034845` | CI rejected both, as it should |
| `refute` and `feasible` proved separately, statements pinned | `1a1d068` | CI green |
| Independent review of `b6d578a` | | No soundness defect. Its findings are listed below |
| First findings fixed | `f40c235` | CI green. Recheck by the same reviewer: again no soundness defect, three ways past `check.sh` |
| Second findings fixed | the commit that adds this line | See the pull request for the CI state of the latest head |

| Check | Command | Last outcome |
|---|---|---|
| Proofs, audit, `leanchecker` | `verification/check.sh --proofs` | pass at the latest head |
| Translation | `verification/extract.sh --check` | CI only, see below |
| Broken kernels | `verification/controls.sh` | 11 of 11 rejected |
| Broken Rust | `python3 validation/checker_mutants.py` | 31 of 31 caught |
| Differential | `KERNEL_CASES=1000000 cargo test --release --features temporal --test verified` | 1,000,000 agree, with the kernel of `f40c235` |
| Lasso and earlier search | `RELAY=1 integration/lasso/run.sh` | 216 agree, at `4034845` (same kernel) |

## Review findings

| Finding | Resolution |
|---|---|
| Predicates are evaluated on the whole graph, so partial ones panic | Kept and documented. The proofs need complete tables |
| Product limits also stopped the search for a fair run | Fixed, with a test |
| Hash tables did not grow, quadratic time with many obligation sets | Fixed and proved. 1,000 states with 14 nested `next` went from over 60 s to 1.6 s (11.3 s before this work) |
| CI did not notice a weakened theorem, or, in the second round, one gutted through a type class instance | The audit prints specification and statements and restates the main theorems. Instances and notation are banned. Both attacks are rejected |
| `check.sh` accepted a redirected kernel module, in the second round behind `pub(super)` | `shipped.py` rejects any redirect, inline module or commented-out call. Four variants tried |
| A proof can bypass Lean's kernel with a debug option, in the second round from a subfolder | All Lean files are scanned and rechecked. The word list and `leanchecker` each reject it alone |
| Nothing tested that a growing table keeps its entries | Test and mutant added |
| The parallel search could supply the feasibility answer of `Assuming::check` | It no longer can |
| Missing documents, unpinned downloads in CI | Added and pinned |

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
