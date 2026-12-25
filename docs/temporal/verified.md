# The verified checker

`Graph::check` decides LTL under weak and strong fairness with
[`src/temporal/kernel.rs`](../../src/temporal/kernel.rs). Charon and Aeneas translate that
file to Lean, and Lean proves, for every finite graph, formula and list of fairness classes:

* **`Verified`**: every fair execution satisfies the formula.
* **`Violated(trace)`**: the trace is a fair execution that violates it.

Users of the crate need none of these tools. CI reruns the translation and the proofs.

This page separates three things. **Proved** means a Lean theorem about the translated Rust.
**Tested** means evidence from finitely many runs. **Open** means neither.

## How a verdict is produced

```mermaid
flowchart TD
  M["Rust Model, formula, fairness"] --> E["Graph::explore<br/>exact state equality"]
  E --> L["lower.rs<br/>evaluate closures, copy rows, flatten formula"]
  L --> T["Tables: graph, classes, subformulas, atoms"]
  subgraph V ["kernel.rs: translated to Lean and proved"]
    T --> C["Check that the tables are well formed"]
    C --> P["Tableau and reachable product"]
    P --> S["Components, then fairness pruning"]
    S -- "nothing survives" --> OK["Verified"]
    S -- "a component survives" --> W["Build a lasso"]
    W --> R["Replay it on the input tables"]
    R -- "passes" --> BAD["Violated"]
    R -- "fails" --> I["Internal"]
  end
  BAD --> F["lower.rs: replay on the original closures"]
  F --> U["Verdict"]
  OK --> U
  I --> U
```

Everything outside the box is unverified. The two verdicts rest on different arguments. `Verified` needs
the whole search to be complete. `Violated` needs only the replay to be right, so a bug
in the witness construction could lose an answer but not invent a counterexample.

## The theorems

They are in [`Proofs/Main.lean`](../../verification/lean/Proofs/Main.lean). Read
[`Proofs/Spec.lean`](../../verification/lean/Proofs/Spec.lean) first. It defines runs, LTL and fairness
without mentioning the kernel.

| Theorem | Statement |
|---|---|
| `verified_sound` | If `check` returns `Verified`, every run that is fair to all classes satisfies the formula. |
| `violated_genuine` | If `check` returns `Violated t`, then `t` starts in an initial state, follows existing edges into a nonempty closed cycle, and the run that repeats the cycle is fair and violates the formula. |
| `infeasible_sound` | If `check` returns `Infeasible`, no run is fair. |
| `verified_not_vacuous` | `Verified` under fairness assumptions also means that a fair run exists. |
| `check_total` | `check` returns on every input, well formed or not. It does not panic, overflow, index out of bounds or loop forever. Running out of memory is not modelled. |
| `invalid_malformed` | `Invalid` is returned only for malformed tables. |
| `refute_verified_sound`, `refute_violated_genuine`, `feasible_infeasible_sound`, `feasible_witness_sound` | The same for the two functions that `check` consists of, which some callers use separately. |
| `components_spec` | Two active nodes get equal labels exactly when each reaches the other through active nodes. |
| `represents_graph`, `represents_fairness`, `denotes_exists` | The hypotheses can always be met: every table describes some system, and every well-formed formula table some formula. |

"Every finite graph" means up to 4·10⁹ states and edges, with at least one initial state. Larger or malformed tables give `Invalid`. Without
fairness assumptions `Verified` does not promise that a run exists, but exploration leaves no state without a step, so one does.

The hypotheses are that the tables represent the system, the classes and the formula, and that
the stop signal returns some answer each time it is asked. It may answer anything. Every theorem depends only on `propext`, `Classical.choice`
and `Quot.sound`, the standard axioms of Lean. The generated Lean code is executable
and contains no opaque definition or axiom.

### What is not proved

**Decisiveness is open.** The theorems do not say that `check` always reaches `Verified`,
`Violated` or `Infeasible`. Two other answers are possible, and the crate reports both as
`Inconclusive`:

* `Stopped`: the caller interrupted the search or a size limit was reached. It is not proved
  that nothing else causes it.
* `Internal`: the search found a component but its lasso failed replay. It is not proved that this cannot
  happen. It did not happen in the million random cases below.

**Speed is not proved either.** For instance, the proofs do not need a table to find every entry it holds. A lost entry could only add work, and a test
checks that none is lost.

Closing the first gap needs the converse of the tableau argument (an accepting component yields a run that violates
the formula), completeness of the breadth-first tour, and a bound on the length of the trace.

## From Rust to theorems

Each Rust function has a definition of the same name in `verification/lean/Kernel.lean`. A loop
becomes a separate recursive definition ending in `_loop`.

| Step | Rust in `kernel.rs` | Proof file and main lemma |
|---|---|---|
| Input checks | `valid_graph`, `valid_classes`, `valid_formula` | `Valid.lean`: `valid_formula_spec` |
| Meaning of the subformula table | `Node` | `Semantics.lean`: `denotes_iff` |
| Truth values that need no temporal reasoning | `read_letters`, `number` | `Letters.lean`, `Numbering.lean`: `number_spec` |
| Expansion of obligations | `resolve`, `until`, `release`, `finish` | `Tableau.lean`: `resolve_spec`. `Cases.lean`: `case_spec` |
| Reachable product | `explore`, `successors`, `join`, `intern` | `Product.lean`: `explore_spec` |
| Strongly connected components | `components`, `walk`, `merge`, `close` | `Components.lean` (the algorithm), `Search.lean` (the Rust): `components_spec` |
| Weak, strong and until acceptance | `accepting`, `judge`, `met`, `discard` | `Accept.lean`: `accepting_spec` |
| Lasso construction and projection to the graph | `witness`, `tour`, `extend`, `project` | `Witness.lean`: `witness_spec` (it returns, nothing more) |
| Replay | `refutes`, `connected`, `fair_trace`, `holds` | `Rows.lean`, `Lasso.lean`, `Replay.lean`, `Violated.lean`: `refutes_spec` |
| Composition | `search`, `refute`, `feasible`, `check` | `Main.lean` |

The component search keeps a stack of open components and merges them when an edge returns
to an older one. It has no low-link values, unlike Tarjan's algorithm on the `explore/lasso-scc`
branch. No code or proof from that branch or from Lasso is used here. Both serve as comparisons.

## Which calls are covered

| Entry point | Decided by | Status |
|---|---|---|
| `Graph::check` | `kernel::check` | Proved: the four theorems on verdicts |
| `Assuming::check` | `kernel::feasible` once, then `kernel::refute` | Proved: the `feasible_*` and `refute_*` theorems |
| `check_parallel` with one worker | as above | Proved |
| `Graph::fair_eventually` with assumptions, `Property::eventually` and leads-to with fairness on a `Graph` | `kernel::refute` | Proved |
| `check_parallel` with more workers | `tlx-live` and `components.rs` | Not proved, tested against `check` |
| `product_evidence` | `tlx-live` | Not proved, kept as an independent cross-check |
| `Partial::check` | `kernel::refute`, with a class that keeps cycles away from states with missing steps | Counterexamples: proved for the tables. It gives no other verdict |
| `all_violations` | `kernel::feasible` once, then `kernel::refute` for each round | "No violation outside the groups": proved for the formula of the rule. That the formula matches the names: not proved |
| `eventually`, `dense_eventually` and `parallel_eventually` | specialised searches | Not proved |
| `sample_violations` | `tlx-live` and `components.rs` for violations, `kernel::check` for their absence | Violations: not proved, each replayed. Absence: proved |
| Invariants, reachability, steps, deadlocks, ranking | `basic.rs` | Not proved |
| CTL | independent Lean evaluator and ranked certificates | [Fixed-point semantics and path correspondence](../../verification/BRANCHING.md). Rust worklist outside the proof |
| CTL* with or without fairness | optional kernel search and replay | [Reduction under explicit hypotheses](../../verification/BRANCHING.md). Default shared product outside the proof |
| Disk graphs, refinement, inclusion, symmetry | separate modules | Not proved |
| `Model::check`, `BfsChecker`, `DfsChecker`, `Simulator` and Explorer | upstream checkers, with `checker/liveness.rs` | Not proved |
| `Graph::replay`, `fair`, `holds` | `replay.rs`, `fair.rs`, `ltl.rs` | Not proved, used as a second check on counterexamples |

The whole of the LTL constructor set is covered: constants, state and action atoms, the Boolean
connectives, `next`, `until` and `release`. The constructors for `eventually`, `always`, implication,
leads-to and weak until expand into these, and `Spec.lean` proves that the expansions mean what they should.

## Semantics

* **Runs are infinite.** Exploration adds a silent self-loop at terminal states (`Mode::Terminal`) or at every
  state (`Mode::Tlc`). The kernel sees these as ordinary edges. The theorems speak about the completed graph.
* **Weak fairness**: a class that is enabled from some point on is taken infinitely often.
  **Strong fairness**: a class that is enabled infinitely often is taken infinitely often.
* **Enabledness** belongs to the state. By default a class is enabled where one of its edges leaves. An
  explicit predicate can say otherwise, and need not agree with the edges.
* **No fair run** is reported as `Inconclusive(NoFairBehavior)`, never as `Verified`. The progress
  checks on `Property` are the exception and keep their earlier convention: they pass if no run is fair.
* **Action atoms** read the step being taken. Parallel edges are different steps.
* **Interruption** and size limits give `Inconclusive`.

## From a model to the tables

The theorems start at the tables. The following is assumed about how these are made, and tested, not proved.

1. Every initial state of the model is a root, and every root is an initial state.
2. Every successor of an explored state is explored, and each row holds exactly the steps of its state.
3. States are identified exactly when they are equal. `Graph` compares states with `Eq`, not fingerprints. `Eq` and `Hash`
   must agree, and equal states must behave alike.
4. Each atom and fairness table holds what the closure returns. A closure must be a pure function of its arguments.
5. Exploration hides nothing. A boundary or limit that cuts a transition makes `Graph::explore` fail.
6. `lower.rs` copies rows and flattens the formula faithfully, and maps outcomes to verdicts as shown above.

Whether the model describes the real system, network and environment is outside all of this. For an actor model that includes message
loss, crashes and timing.

## What must be trusted

* The definitions in `Spec.lean`, and the statements in `Main.lean`.
* Lean's kernel and the three axioms above. Mathlib and the Aeneas library are checked by Lean when they are compiled. CI builds the Aeneas library but
  downloads compiled Mathlib files, so there the Mathlib cache is trusted too. Leave out `FETCH_MATHLIB` to build it from source.
* Charon and Aeneas, including the Aeneas model of `Vec` and of machine integers. The model covers 32-bit and 64-bit `usize`.
  It has no notion of running out of memory or stack.
* `rustc`, LLVM and the hardware. Charon reads the kernel through its own nightly compiler, not the one that builds the crate.
* `lower.rs`, exploration and the closures, as listed above.

The kernel has no dependencies, `unsafe`, macros of its own, conditional compilation or calls into other crates.
From the standard library it calls only `Vec` (`new`, `push`, `len`, `clone`, indexing and the `vec!` macro),
`usize::wrapping_add`, `wrapping_mul` and `wrapping_sub`, all of which Aeneas models. The one callback is `Poll::poll`.

## Checking it again

```sh
verification/check.sh               # translate, compare, prove and audit
verification/check.sh --proofs      # without the translation
verification/controls.sh            # break the kernel eleven ways, each must be rejected
```

The first needs Linux on x86-64, `rustup`, `curl` and Lean 4.36.0 (`elan` finds it from `lean-toolchain`).
Set `FETCH_MATHLIB=1` to download compiled Mathlib files. The Aeneas release is pinned by digest, Mathlib by revision.

CI fails if

* `Kernel.lean` differs from a fresh translation, which also happens after any change in meaning to `kernel.rs`,
* a proof fails, or uses `sorry`, `admit`, `native_decide`, a new axiom or an opaque or external definition,
* `leanchecker` rejects a compiled proof when it replays it with Lean's kernel alone,
* the printed specification, or the statement or axioms of a listed theorem, differ from `audit.expected`, or a main theorem does not prove its restatement
  in `Audit.lean`,
* the crate redirects or replaces the translated module, or no longer calls it (`verification/shipped.py`),
* a negative control passes.

These checks are meant for mistakes and careless edits. Someone who can change the checks themselves can defeat them, so review changes to `verification/`.

**After changing `kernel.rs`**, run `verification/extract.sh`, repair the proofs and commit `Kernel.lean`. Never edit
`Kernel.lean`. **After changing `lower.rs`** or exploration no proof fails, so review these by hand against the list above and
run the tests below. **After changing `Spec.lean`** or a statement, the audit fails until `audit.expected` is
regenerated with `lake env lean Proofs/Audit.lean`. Read that difference as carefully as a proof.

## Tests

These are evidence for the parts without proofs, and independent of the theorems for the rest.

| What | Command | Result |
|---|---|---|
| Kernel against the search it replaced, random graphs, formulas and fairness | `KERNEL_CASES=1000000 cargo test --release --features temporal --test verified` | 1,000,000 agree: 390,419 verified, 529,219 violated, 80,362 infeasible |
| Every three-vertex graph and active set, against transitive closure | `cargo test --features temporal kernel_tests` | 4,096 agree |
| Cycle and chain of 100,000 vertices | same | pass |
| Weak against strong fairness, infeasible and never enabled classes, leader election | `cargo test --features temporal --test verified` | pass |
| 31 faults in the kernel, the adapter, the older searches, the grouping of violations and partial exploration | `python3 validation/checker_mutants.py` | 31 caught |
| Independent brute-force oracle written by a reviewer, random graphs, nested formulas and mixed fairness | not in the repository | 386,000 agree at `b6d578a`, and 360,000 more at `f40c235` |
| 11 faults in the translated kernel | `verification/controls.sh` | 11 rejected by the proofs |
| Kernel, the earlier search and Lasso on real models | [`integration/lasso`](../../integration/lasso/README.md) | 216 answers agree, up to 986,231 states |

## Migration

The public API is unchanged and there is nothing to enable. Three things can differ.

* **Counterexamples** can be different traces than before. Both kinds replay.
* **Predicates must be total.** Atoms are evaluated on every state or step of the graph before the search. Earlier, `small or t` skipped `t`
  on small states. A predicate that panics on some reachable state, such as an index into a short table, now always panics. Put the
  guard inside the predicate.
* **`product_nodes` and `product_edges`** count the kernel's product, so a limit can trigger at another point. It
  still gives `Inconclusive`.

`check_parallel` with several workers behaves as before.
