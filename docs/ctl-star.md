# CTL* on a finite graph

Does **one execution** visit two checkpoints infinitely often while retaining an escape route at every step? In CTL* this is `E (GF a ∧ GF b ∧ G (EF exit))`. The outer existential binds both recurrence obligations to one path. The inner existential can choose a different escape path at every visit. Splitting the outer existential into two queries would allow incompatible choices.

```rust
use stateright::{Model, temporal::{CtlStar, Graph, Verdict}};

fn check<M: Model<State = u8>>(graph: &Graph<M>) -> Verdict {
    let a = CtlStar::state("checkpoint A", |&s| s == 1);
    let b = CtlStar::state("checkpoint B", |&s| s == 2);
    let exit = CtlStar::state("exit", |&s| s == 3);
    let path = a.eventually().always()
        .and(b.eventually().always())
        .and(exit.eventually().exists().always());
    graph.check_ctl_star(&path.exists())
}
```

## Semantics

* `CtlStar::state` and `constant` are state formulas. Combine formulas with `!`, `and`, `or` and `implies`.
* State formulas are also path formulas. Compose paths using `next`, `until`, `release`, `weak_until`, `always`, `eventually` and `leads_to`. Apply `exists` or `forall` to a path formula to obtain a state formula. A temporal operator outside all quantifiers at the root gives an invalid-formula result.
* Every initial state must satisfy the root. `ctl_star_labels` returns one truth value per reachable state in graph order. A violation identifies a failing initial state. Inspect subformula labels to diagnose alternate futures. This root alone cannot certify the branching-time verdict.
* Quantifiers range over all infinite paths of the completed graph. Terminal mode adds a self-loop at dead ends. Tlc mode allows stuttering everywhere, which can change next and progress properties. No fairness assumptions are implicit. Encode conditions explicitly inside each relevant quantifier, for example `A (GF service → F done)` with service represented in state. Check existence of the assumed path separately to avoid vacuity.
* Use the specialized [CTL evaluator](ctl.md) for CTL formulas, `always_reachable` for a shortest path to an unrecoverable state, and `Graph::check` for LTL with action atoms, fairness and replayable lassos.

## Algorithm and bounds

The evaluator labels nested state subformulas first and substitutes their truth vectors into the enclosing path formula. Each existential quantifier seeds a single generalized Büchi product from **every** graph vertex. A cyclic strongly connected component is accepting when each until obligation has some internal edge on which it is not deferred. Strong connectivity permits a repeated walk visiting all these edges. Reverse reachability from accepting components gives the satisfying roots. Universal quantification uses duality. Shared formula nodes are memoized by identity.

The in-memory product can grow exponentially with the path formula. Set product node and edge limits per quantifier and a shared deadline or cancellation flag. Budget exhaustion gives `Inconclusive`. Expression recursion and the LTL tableau have depth guards of 256 including derived connectives. Disk-backed graphs, transition predicates and fairness parameters are outside this API.

Run `cargo test --features temporal --test ctl --test ctl_star` for fixed-point and LTL comparisons, branching examples, multiple initial states, stuttering and resource limits.
