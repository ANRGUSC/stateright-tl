# The Lasso worker

A small Lean program around [verse-lab/Lasso](https://github.com/verse-lab/Lasso) that decides the LTL queries of `Graph::check` for the Rust library. For use, start with the [guide](../../docs/temporal/lasso.md). The neighbouring [integration/lasso](../lasso/README.md) is something else: a benchmark of the Rust kernel against Lasso, outside the library.

| File | Contents |
|---|---|
| [setup.sh](setup.sh) | builds and installs the worker from pinned sources |
| [PROTOCOL.md](PROTOCOL.md) | messages, the correspondence between Rust and Lean, side conditions, parallel steps |
| [Bridge.lean](Bridge.lean) | the query and the proofs about its answer |
| [Main.lean](Main.lean) | decoding, encoding and the request loop |
| [BuildInfo.lean](BuildInfo.lean) | placeholder that setup.sh replaces |
| [compare.py](compare.py), [suite.rs](suite.rs) | both engines on real models, with measurements |
| [downstream.sh](downstream.sh) | use from a new crate, offline and without Lean |
| [results/](results/README.md) | the verdicts of the first experiment, and current measurements |

## Design

**A process, not a library.** Lean's runtime would otherwise be linked into every program that enables the feature, and a crash or runaway search would take the caller with it. A process can be stopped at any time and needs no Lean on the user's machine once built.

**The graph once, predicates as bits.** Rust sends numbers, never states. The graph is 4 bytes per state and per step. Each predicate is one bit per state or step, sent when a formula first uses it. A session therefore pays for the graph once and then only for new predicates.

**Lasso gets the formula, not Rust's automaton.** It negates, translates and searches by itself. Fairness goes in as an implication, which Lasso recognizes and decides per component instead of translating it.

**Feasibility only when it matters.** A violating run is itself fair, so Lasso looks for a fair run only after it found no violation, and once per session.

**No limits it cannot keep.** Lasso has no counterpart to `product_nodes`, `product_edges` or `bytes`, so graphs with those limits are refused.

## Tests

| What | Where | Needs the worker |
|---|---|---|
| known answers, generated queries, sessions, limits | [tests/lasso.rs](../../tests/lasso.rs) | yes, ignored by default |
| 26 kinds of misbehaving worker, handshake, discovery, the verdict table, records | [tests/lasso_faults.rs](../../tests/lasso_faults.rs) | no |
| no Rust search in Lasso mode, all pairs of verdicts, lowering, cache | [src/temporal/lasso/tests.rs](../../src/temporal/lasso/tests.rs) | one of them |
| the subset oracle and its exhaustive family | `COMPARE_LASSO=1` with [validation/campaign.py](../../validation/campaign.py) and [oracle.py](../../validation/oracle.py) | yes |
| deliberate faults in the bridge | [validation/lasso_mutants.py](../../validation/lasso_mutants.py) | builds its own |
| heartbeat, leader election, Malachite | [compare.py](compare.py) | yes |

```sh
integration/lasso-worker/setup.sh
cargo test --features temporal-lasso -- --include-ignored
python3 integration/lasso-worker/compare.py --malachite ../malachite
```

An ignored test fails if the worker is missing. [The workflow](../../.github/workflows/lasso-worker.yml) runs all of the above except the mutants on every pull request. The ordinary Rust workflow builds and tests the feature without Lean.

To work on the Lean sources, use `setup.sh --build DIR` with a directory outside the repository, which makes later builds quick. Any change to them changes the digest, so run it again before testing.

## Provenance and licenses

| Component | Revision | License |
|---|---|---|
| [verse-lab/Lasso](https://github.com/verse-lab/Lasso) | `221eed6f68db435a6336282cb78134ffa5bc0e6b`, 10 December 2026 | Apache-2.0 |
| [verse-lab/Lentil](https://github.com/verse-lab/Lentil) | `9659a16e2b4e1c234644e2ac930733b3841d1aec` | Apache-2.0 |
| [batteries](https://github.com/leanprover-community/batteries) | `b4b25a3886a16daacaf6615c2eea7170a6e8f458`, v4.36.0 | Apache-2.0 |
| [aesop](https://github.com/leanprover-community/aesop) | `66ff77cf0c4c898799e4b94d14db55f7a02d0c5a`, v4.36.0 | Apache-2.0 |
| [Lean](https://github.com/leanprover/lean4) | 4.36.0 | Apache-2.0, and the licenses of what its runtime includes, among them the [GMP](https://gmplib.org) library under LGPL-3.0 |

This was the tip of Lasso's main branch on 24 December 2026, and the revision of the [first experiment](https://github.com/ANRGUSC/stateright-tl/tree/explore/lasso-scc). [lake-manifest.json](lake-manifest.json) pins all four packages. Nothing of theirs is copied into this repository. The worker you build contains their code, so setup.sh installs their licenses next to it. Pass them on if you distribute the executable. GMP is linked statically, and the LGPL has conditions for that beyond passing on its text. The files here are under the license of this repository.

The toolchain is separate from that of [certification](../../certification/README.md), which uses Lean 4.19.0.

To move to a newer Lasso, change the revision in `lakefile.toml`, `setup.sh` and `src/temporal/lasso.rs`, the toolchain if needed, run `lake update` in a copy and take over its manifest. The proofs in `Bridge.lean` show whether the theorems still say what is needed. Then run everything above.
