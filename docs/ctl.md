# Checking branching-time properties

Use `Graph::check_ctl` for propositional computation tree logic (CTL) on a
complete in-memory graph. In this example a worker can retry forever or
recover. Every reachable state has a path to recovery, even though recovery
is not inevitable.

```rust
use stateright::{Model, temporal::{Ctl, Graph, Limits, Mode, Verdict}};

struct Retry;
impl Model for Retry {
    type State = bool;
    type Action = bool;

    fn init_states(&self) -> Vec<bool> { vec![false] }
    fn actions(&self, healthy: &bool, out: &mut Vec<bool>) {
        if !healthy { out.extend([false, true]); }
    }
    fn next_state(&self, _: &bool, action: bool) -> Option<bool> { Some(action) }
}

let g = Graph::explore(&Retry, Mode::Terminal, Limits::default()).unwrap();
let healthy = Ctl::state("healthy", |s: &bool| *s);
assert_eq!(g.check_ctl(&healthy.clone().ef().ag()), Verdict::Verified);
assert!(matches!(g.check_ctl(&healthy.clone().af()), Verdict::Violated(_)));
assert_eq!(g.ctl_labels(&healthy.eg()).unwrap(), [false, true]);
```

## Semantics

Read chained methods from the outside in. For example, `p.ef().ag()`
denotes AG EF p. Every temporal operator has its own path quantifier.
The state formula can combine atoms, constants and subformulas with `!`,
`and`, `or` and `implies`.

| Path condition | Some path | Every path |
|---|---|---|
| Next state satisfies p | `p.ex()` | `p.ax()` |
| p holds now or later | `p.ef()` | `p.af()` |
| p holds throughout | `p.eg()` | `p.ag()` |
| q eventually holds and p holds at all earlier steps | `p.eu(q)` | `p.au(q)` |

Quantification includes all paths under the graph's completion mode.
`Mode::Terminal` repeats a dead end forever. `Mode::Tlc` permits an
extra self-loop everywhere, so AF p can fail solely because a state
without p can stutter forever. CTL checks use no fairness restrictions. For fair paths, write the formula
in [CTL*](ctl-star.md#fairness) and use `Graph::check_fair_ctl_star`.
State predicates must depend only on the modeled snapshot. Include a
bounded monitor in the state to reason about past events.

For a top-level AG formula, a violation includes a shortest replayable
prefix to a state that fails the inner formula. For any other top-level
formula the returned trace identifies a failing initial state. In either
case replay confirms the route. To inspect a branching claim, use
`ctl_labels` on the relevant subformula. For AG EF p, the false labels of
EF p identify the entire region from which p cannot be reached. The direct
`Graph::always_reachable` check remains available for this special case.

## Algorithm and limits

The checker labels shared subformulas once per call. For strong until,
start from the goal states and propagate backward through states satisfying
the guard. EU adds a predecessor on the first matching edge. AU waits for
all outgoing edges, counting parallel edges separately. EG and AG use
duality with AF and EF. For k distinct subformula nodes, n states and m
completed edges, time is O(k(n + m)) plus predicate cost and auxiliary space
is O(kn + m). The graph's deadline and cancellation token are checked during
evaluation. Graph storage limits cover exploration. The extra labeling
space must fit in memory. CTL uses no LTL product budget.

## Checking a CTL result independently

For a branching claim, a single path may leave other required branches
unexamined. Use `ctl_certificate` to export truth labels for every distinct
subformula, including a rank for each until calculation. The following
example checks whether all initial states can eventually reach state 1.

```rust
use stateright::{Model, temporal::{Ctl, CtlCertificate, Graph, Reason}};

fn checked<M: Model<State = u8>>(g: &Graph<M>) -> Result<bool, Reason> {
    let f = Ctl::state("healthy", |&s| s == 1).ef();
    let bytes = serde_json::to_vec(&g.ctl_certificate(&f)?).unwrap();

    // A separate process can reconstruct the problem from its own model.
    let problem = g.ctl_problem(&f)?;
    let evidence: CtlCertificate = serde_json::from_slice(&bytes).unwrap();
    problem.satisfies(&evidence)
}
```

`Ok(false)` means a valid certificate establishes a violation. Invalid
evidence returns an error. `problem.validate(&evidence)` returns the checked
root labels in graph order. The problem is also serializable. When reviewing
someone else's result, independently establish that the completed graph,
roots, formula and atomic tables match the intended query. Generating the
problem evaluates atomic closures again. They must be pure and total.

The Rust validator scans forward edges. For EU every included non-goal
state must satisfy the guard and have an included successor of smaller
rank. For AU every successor must meet this condition. Strict descent
rules out cycles that justify themselves. The validator also checks that
no goal or eligible predecessor was omitted. EG and AG certificates rank
the complementary until problem. Validation costs O(k(n + m)).

For small problems, `problem.lean_source(&evidence)` produces a Lean
module that checks the ranks, independently recomputes the labels of
each subformula and proves the result at the initial states. Run the
example from the repository root with the Lean toolchain specified in
`verification/lean/lean-toolchain`.

```sh
cargo run --features temporal --example ctl_certificate > Instance.lean
cd verification
lean -o BranchCTL.olean BranchCTL.lean
LEAN_PATH=. lean ../Instance.lean
```

The theorem concerns the printed tables under CTL fixed-point semantics.
A separate [Rust correspondence theorem](../verification/CTLBridge.lean)
covers the translated until loop under storage and polling contracts.
Graph construction and predicate translation remain trusted. Lean's bounded iteration may
require substantially more resources than the local rank checks.

For a second search on a small graph, embed a CTL query using
`let star = f.as_ctl_star()?;` and compare `g.ctl_labels(&f)?` with
`g.kernel_ctl_star_labels(&star, &[])?`. The embedding assumes no fairness
and a completed graph. It preserves DAG sharing. The CTL* depth and product
limits apply to the second search. See the [proof map](../verification/BRANCHING.md).
