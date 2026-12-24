# Permutation symmetry in temporal graphs

Use `temporal::Symmetry` to intern one representative for each class of
interchangeable replicas or clients. For example, suppose four independent
replicas can each persist a write once. Their entire state is four booleans.
Sorting the bits gives five possible counts of completed writes instead of
sixteen labelled configurations. The unit tests exercise this reduction in
both completion modes.

A larger test delivers two distinct writes independently to seven replicas.
Each replica has four masks of received writes. The full graph contains
4⁷ = 16,384 states and exhausts a 10,000-state budget. The permutation
quotient contains 120 states, one per histogram of masks. The test checks
the quotient against the unbounded-budget full graph for the delivery
labels and the predicate that both writes reached every replica. This is a
delivery model. Elections, failures and transaction dependencies would
require their own measurements.

```rust
use stateright::temporal::{Limits, Mode, Reason, Symmetry, Verdict};
use stateright::Model;

fn check<M: Model<State = [bool; 4], Action = usize>>(model: &M) -> Result<(), Reason> {
    let quotient = Symmetry::new(model, |bits: &[bool; 4]| {
        let mut key = *bits;
        key.sort_unstable();
        key
    });
    let done = |s: &[bool; 4]| s.iter().all(|b| *b);
    let graph = quotient.audit(Mode::Terminal, Limits::default(), done, |_, _, _| ())?;
    assert_eq!(graph.always_reachable(done), Verdict::Verified);
    Ok(())
}
```

The adapter normalizes initial states and real targets before interning.
It keeps action slots and parallel edges. Replaying a path re-executes the
**quotient** model, where replica numbers can change meaning on each step.
For concrete diagnostics, reproduce failures on the original model. Query
the returned graph explicitly. A `Specification` for the original model does
not fit the adapter, whose states and actions have other types.

## Checking the reduction

For each reachable concrete state, `audit` compares the supplied observations
with those of its representative. It also compares sets of outgoing triples
consisting of the target class, real or synthetic step, and step observations.
This check in both directions establishes labelled strong bisimulation for
the supplied observations. Include all state predicates and all explicit
fairness enabledness conditions in the state callback. Include each step
predicate and fairness class membership in the step callback. A tuple of
booleans is convenient. Each real edge has some action and a synthetic stutter
has none. The audit applies graph bounds to each exploration separately and
returns an error if either is incomplete. It needs both graphs in memory.

When equivariance is established independently, use
`Graph::explore(&quotient, mode, limits)` to avoid constructing the concrete
graph. This assumes the obligations above for the actual queries and model.
A passing audit for four replicas alone does not establish them for five.
Boundary pruning and non-idempotent representatives fail with `Reason::Boundary`.

Only permute interchangeable identities and update all references to them,
including message endpoints, owners and client history. Existing state types
can pass `Representative::representative` as the canonicalizer. Sorting
records alone can invalidate a link or an observation about a specific
replica. Even a step predicate such as “the slot named by this action is now
set” can change when normalization moves the updated bit. Keep distinguished
identities fixed or omit the reduction in these cases. No amount of state
reduction or particular state cap is guaranteed.

Run `cargo test --features temporal --lib temporal::symmetry` for positive and
negative checks, trace replay and budget tests.
