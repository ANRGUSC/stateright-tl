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
