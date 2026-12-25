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
* Every initial state must satisfy the root. `ctl_star_labels` returns one truth value per reachable state in graph order. A violation from `check_ctl_star` identifies a failing initial state and has an empty cycle. `check_fair_ctl_star` also accepts an empty list of assumptions and gives more evidence. When one path is enough to explain the failure, as for a universal claim, its trace has a cycle and refutes the claim. An empty cycle there only identifies the state, because no single path refutes an existential claim. The cycle is also empty if a deadline, cancellation or product limit stops the search for the path after the violation is established.
* Quantifiers range over all infinite paths of the completed graph. Terminal mode adds a self-loop at dead ends. Tlc mode allows stuttering everywhere, which can change next and progress properties. `check_ctl_star` assumes no fairness. Use `check_fair_ctl_star` for the assumptions described below.
* Use the specialized [CTL evaluator](ctl.md) for CTL formulas, `always_reachable` for a shortest path to an unrecoverable state, and `Graph::check` for LTL with action atoms, fairness and replayable lassos.

## Fairness

Two proposers can preempt each other forever. A failure detector may change the leader for a while before it settles. **From every state, can the system still reach a point after which progress is inevitable?** This is `AG EF A GF decided`. It needs a branching question about possibility around a universal claim that only holds under fair scheduling.

```rust
use stateright::{Model, temporal::{CtlStar, Fairness, Graph, Verdict}};

fn check<M: Model<State = bool, Action = u8>>(graph: &Graph<M>) -> Verdict {
    let progress = CtlStar::state("decided", |s: &bool| *s).eventually().always();
    let attainable = progress.forall().eventually().exists().always().forall();
    let scheduling = [0, 1].map(|i| Fairness::weak("proposer", move |_, a: &u8, _| *a == i));
    graph.check_fair_ctl_star(&attainable, &scheduling)
}
```

Run `cargo run --features temporal --example leader` for the full model. Two designs give the same answers to `AG EF decided`, to fair LTL `GF decided` and to the formula above without fairness. Only the fair formula separates the design that defers to the leader from the one where proposers duel.

* **Every** quantifier, however deeply nested, ranges over the paths that satisfy all the supplied `Fairness` classes. The classes are the ones used by `Graph::check` and may observe actions. Different assumptions for different quantifiers are not supported.
* Where a state has no fair path, `exists` is false and `forall` is vacuously true. This can only happen with an explicit `enabled` predicate. `fair_ctl_star_labels` reports these values. `check_fair_ctl_star` returns `NoFairBehavior` if some initial state has no fair path and no other initial state fails. `Graph::check` is more permissive and only requires one fair path overall.
* `ctl_star_witness(path, fairness, id)` returns a fair path from any reachable state that satisfies a path formula. To explain a nested failure, find the state with labels, then ask for a witness of the negated path formula there. The trace starts in an initial state for `replay` and `display`, and the formula holds from hop `from`.
* Each returned lasso is checked again for fairness and for the path formula by evaluators that do not use the product. Inside that check, nested quantifiers take their values from the labels. A path is therefore complete evidence only if the formula has no nested quantifier.

## Algorithm and bounds

The evaluator labels nested state subformulas first and substitutes their truth vectors into the enclosing path formula. Each existential quantifier seeds a single generalized Büchi product from **every** graph vertex. A cyclic strongly connected component is accepting when each until obligation has some internal edge on which it is not deferred and each fairness class is satisfied. A weak class needs an internal edge that takes it or a node where it is disabled. A strong class needs an internal edge that takes it or no node that enables it. If only strong classes fail, remove the nodes that enable them and decompose the rest again, at most once per strong class. Enabledness always refers to the full graph. Strong connectivity permits a repeated walk visiting all these edges. Reverse reachability from accepting components gives the satisfying roots. Universal quantification uses duality. Shared formula nodes are memoized by identity.

The in-memory product can grow exponentially with the path formula. Set product node and edge limits per quantifier and a shared deadline or cancellation flag. Budget exhaustion gives `Inconclusive`. Expression recursion and the LTL tableau have depth guards of 256 including derived connectives. Disk-backed graphs and transition predicates in formulas are outside this API. Fairness classes can observe actions.

Run `cargo test --features temporal --test ctl --test ctl_star --test fair_ctl_star` for fixed-point and LTL comparisons, branching examples, multiple initial states, stuttering and resource limits. The fair tests compare 6,000 seeded cases, with nested quantifiers and up to three classes, against an oracle that enumerates every recurrent edge set. Another 4,000 cases compare single quantifiers with `Graph::check` at every root. These are empirical checks on graphs of up to four states, not a proof.

## Checking nested queries through the LTL kernel

Use the shared product above for routine model checking. For small graphs,
`kernel_ctl_star_labels` and `check_kernel_ctl_star` provide a second search
using the serial LTL kernel. The label method gives local truth values.
The verdict method checks the initial states, including feasibility. A
violation identifies a failing root and need not have a cycle.

```rust
use stateright::{Model, temporal::{CtlStar, CtlStarCertificate, Fairness, Graph, Reason, Verdict}};

fn audit<M: Model<State = u8>>(
    graph: &Graph<M>,
    fs: &[Fairness<u8, M::Action>],
) -> Result<Verdict, Reason> {
    let exit = CtlStar::state("exit", |&s| s == 3);
    let f = exit.eventually().exists().always().forall();
    let cert = graph.ctl_star_certificate(&f, fs)?;
    assert_eq!(cert.labels, graph.fair_ctl_star_labels(&f, fs)?);
    let bytes = serde_json::to_vec(&cert).unwrap();
    let copy: CtlStarCertificate = serde_json::from_slice(&bytes).unwrap();
    graph.validate_ctl_star(&f, fs, copy)
}
```

For each existential path query, the checker asks whether **all** runs
from the remaining roots satisfy its negation. A violation gives one fair
lasso and establishes membership for its starting state. Remove that state
and repeat. A positive universal verdict settles all remaining roots at
once. With k positive states this needs at most k + 1 kernel searches.
Product limits apply to each call. Cancellation, timeout and product
exhaustion propagate as errors, never negative labels.

An evidence row contains the lassos for one distinct existential query,
after its nested labels have been established. The last row checks fair
continuations if assumptions were supplied. Each trace starts at a local
vertex, which need not be an initial state of the original model. Validation
uses the recipient's model and formula, replays supplied witnesses and
runs a fresh negative search on any residual roots. Supply the same state
and edge order, completion, predicates, fairness and formula DAG sharing.
Validation checks a claim about those inputs. It cannot establish which
inputs the sender originally used. Budget separately for deserialization,
evidence size and replay.

The independent search still shares the Rust formula traversal and predicate
adapter with the default evaluator. See the [proof map](../verification/BRANCHING.md)
for the precise correspondence assumptions and costs.

## Auditing the shared search

Use `graph.check_audited_ctl_star(&f, fs)` for an initial verdict or
`graph.audited_ctl_star_labels(&f, fs)` for truth at every state. Pass
`&[]` for no fairness. Both methods run the shared product and the serial
kernel for each distinct existential row before the evaluator caches it.
For example, a wrong inner answer in **true OR EX p** can leave the outer
answer true. Checking the inner row catches that error even when a final
comparison would pass.

The verdict also checks fair continuation at every vertex when fairness
is supplied. A feasible failing root takes precedence over an infeasible
one. A disagreement yields `Inconclusive(Reason::Internal(_))` or a label
error. A violation identifies a failing root. For a path witness use the
ordinary witness API. Each backend has its own product budget, and both
must finish. Use pure, total predicates because the searches compute
fairness separately. They share the graph, state predicates and traversal,
so agreement alone cannot detect errors common to those inputs.
