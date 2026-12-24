# Proposal: verified component check for upstream Stateright

**Status: not submitted.** Checked against `stateright/stateright` at `5cea78f232c199244bf50dcc12b5f1c420b49060`,
the head of its default branch on 24 December 2026. Three pull requests were open then (45, 54 and 75), none about liveness.

## What fits and what does not

Upstream has its own search in `src/checker/liveness.rs`. It explores on the fly from states where the awaited condition is false,
finds components with Tarjan's algorithm and judges each when it leaves the stack (`fair_part`).

The verified `check` cannot replace this search as a whole:

* It takes a closed graph. Upstream stops at the first counterexample, frees edges as components close, and supports depth limits, so
  it would have to store the whole graph first.
* Its theorems identify states exactly. Upstream identifies them by fingerprint, and a collision can hide a counterexample.
* It would duplicate a search that upstream rewrote four days before this was written.

One part does fit. A component that leaves the stack is closed data, and whether it contains a fair cycle is what `kernel::feasible`
decides. `feasible_infeasible_sound` and `feasible_witness_sound` in [`Main.lean`](../../verification/lean/Proofs/Main.lean) cover the
answer and the returned cycle.

## The change

[`component.patch`](component.patch) replaces `fair_part`, `components`, `cycle` and `steps` with one call. It leaves the outer
search, its limits, memory use and early exit alone.

```sh
git checkout 5cea78f232c199244bf50dcc12b5f1c420b49060            # in a Stateright checkout
cp ../stateright-tl/src/temporal/kernel.rs src/checker/kernel.rs
git apply ../stateright-tl/integration/upstream/component.patch
cargo test --lib
```

All 162 existing library tests pass, including those that fix the exact counterexample. The patch adds one test. On 300,000 random components of
up to six states and three classes, the kernel and the previous functions always agreed on whether a fair cycle exists. The test does not check
the returned actions.
Speed on large components was not measured.

## Why this is a proposal

* It brings about 1,800 lines of Rust in a restricted style to replace about 130, and needs `verification/` (Lean proofs, a pinned Charon and Aeneas) and
  a CI job of about 20 minutes. Maintainers should agree to that before seeing the code.
* The gain is partial. The outer Tarjan search, the restriction to states that avoid the condition, fingerprints and
  `always reachable` stay unverified. Upstream could not claim verified verdicts.
* `feasible` can answer `Internal`, which is not proved impossible. The patch panics there. A merged version needs a
  `StopReason` for it.

## Suggested order

1. Ask in an issue whether a verified core with a Lean CI job is welcome.
2. If not, offer only the differential test. It needs neither Lean nor the kernel if a brute-force oracle takes its place.
3. If so, submit the kernel with this patch, then the proofs and CI job.
4. Later, prove the outer search with exact states, which would allow a claim about verdicts.
