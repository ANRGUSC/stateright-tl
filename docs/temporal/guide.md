# Checking a Rust model

For compact in-memory safety checks, see [Compact storage](compact.md) or `stateright::temporal::CompactGraph`.

Use Rust 1.90 or stable for the optional temporal feature. The default build supports Rust 1.85. The crates.io release of Stateright 0.31.0 does not contain this extension.

```toml
[dependencies]
stateright = { path = "../stateright", features = ["temporal"] }
```

From this checkout, run a recurring wireless example.

```sh
cargo run --features temporal --example wireless
python3 validation/evidence.py
```

The example uses one outstanding request, a lossy channel, a retry opportunity, an acknowledgment and a recurring leader announcement. The sender retries after a loss. The receiver suppresses duplicate effects. When the link is up only intermittently, a continuously-enabled scheduling guarantee alone may never deliver the packet. Remove strong delivery fairness to see a closed retry loop. Remove announcement fairness to see the nodes fail to agree even after message completion. See [the code](../../examples/wireless.rs).

## Migrate an existing Model

Keep init_states, actions, next_state and the actor implementation. Properties and their fairness assumptions go in a `Specification`. A candidate returning None is absent. Return Some(equal_state) for an executed no-op. Supply Clone + Eq + Hash for states and Clone for actions. Stable initial and action order plus PartialEq on actions enable replay. Do not use hidden random choices, I/O, real time, mutable global counters or equality that discards relevant history.

On the default branch `temporal`, BFS and DFS check eventualities on cycles and joins using fingerprints. Switch to `temporal::Graph` for exact equality, explicit completion rules and a distinct inconclusive result when exploration stops early. `Graph::properties` takes the same `Specification` as `Model::check` and applies its fairness assumptions to `Property::eventually` and `Property::leads_to`. The `always_reachable` check asks whether each reachable state has some route to the goal (CTL `AG EF`), independently of fairness. For general state-based branching formulas use `Graph::check_ctl` or `Graph::check_ctl_star` on the in-memory graph. Neither applies fairness. Use `Graph::check_fair_ctl_star` to restrict every path quantifier to fair paths. For arbitrary LTL formulas pass the desired fairness constraints explicitly to `Graph::check`. To check several formulas under the same constraints, use `Graph::assuming`, which evaluates them once. The following complete example shows why the distinction matters.

```rust
use stateright::{Model, Property, Specification, temporal::*};
struct Retry;
impl Model for Retry {
    type State = bool;
    type Action = bool;
    fn init_states(&self) -> Vec<bool> { vec![false] }
    fn actions(&self, done: &bool, out: &mut Vec<bool>) {
        if !done { out.extend([false, true]); }
    }
    fn next_state(&self, _: &bool, delivered: bool) -> Option<bool> {
        Some(delivered)
    }
}
let model = Retry;
let g = Graph::explore(&model, Mode::Terminal, Limits::default()).unwrap();
let delivered = [Property::eventually("delivered", &|s: &bool| *s)];
let results = g.properties(&Specification::new(&delivered));
let Verdict::Violated(t) = &results[0].1 else { panic!() };
assert!(g.replay(t));
println!("{}", g.display(t).unwrap());

let delivery = Fairness::weak("delivery", |_, a: &bool, _| *a);
let goal = Formula::state("done", |s: &bool| *s).eventually();
assert_eq!(g.check(&goal, &[delivery]), Verdict::Verified);
```

A false send can repeat forever. The final assertion assumes that a continuously available successful transmission eventually occurs. Decide whether the deployment warrants that assumption. Loss budgets, eventual connectivity, fair servicing of a timer and eventual radio success are different claims. Model them separately. Changing a loss to None suppresses a real execution. An infinite stream of identical losses should usually be an explicit self-loop.

### From code before the `Specification`

| Before | After |
|---|---|
| `fn properties` and `fn fairness` on a model, `ActorModel::property` | a `Specification` |
| property closures over `(model, state)` | closures over the state, which may borrow |
| `model.checker().spawn_bfs().join()` | `model.check(&spec)`, or `BfsChecker::default().check(&model, &spec)` |
| `graph.properties()` | `graph.properties(&spec)` |
| `spawn_on_demand`, `.serve(address)` | `model.explore(address)`, or the functions in `explorer` |
| `use stateright::*; use stateright::temporal::*;` and the name `Verdict` | add `use stateright::temporal::Verdict;`, since the crate root has a `Verdict` too |

Two changes compile and behave differently. `assert_properties` and `assert_no_discovery` fail if the search did not settle the question. The simulator rejects `always_reachable`. [CHANGES.md](../../CHANGES.md) has the rest.

## Choose the check

| Question | API and interpretation |
|---|---|
| Can this state occur? | reach returns Witness or Unreachable. The default checker’s sometimes is existential. |
| Can a bad state occur? | invariant checks all reachable states including initials. |
| Can an action violate a rule? | step_invariant takes source, real action and target. |
| Can the system get stuck? | deadlocks accepts a predicate marking permitted terminal states. A self-loop is an enabled step. |
| What if the graph is too large? | Partial::explore keeps [what fits the limits](partial.md) and finds violations there. It never verifies. |
| What else is wrong? | invariant_violations, step_violations, deadlock_violations, sample_violations and all_violations go on after the first violation and [group the rest](violations.md). |
| Must P occur at least once? | eventually uses filtered DFS. fair_eventually adds one or more fairness pairs. |
| Must progress recur, or a leader stabilize? | check takes a Formula and a slice of fairness pairs. |
| Do the same transitions refine a specification? | simulates checks a supplied mapping. Then pull back the abstract progress properties and fairness_formula and call check under concrete assumptions. See tests/temporal.rs. |

For one check use verify with a Scope and a descriptive name to obtain a serializable Report. Some(stats) means the complete reachable graph was built. Analysis can still return Inconclusive. Stats count completion edges. The graph APIs return a Verdict. Only Verified establishes a universal claim. Violated carries a path or lasso. Witness establishes existence. Unreachable is exhaustive negative reachability. Inconclusive gives no answer, including NoFairBehavior. Names are labels, not predicate identities. Keep original inputs and source revisions for replay.

## Translate properties

Here p and q are cloneable Formula values. Methods consume their receiver. Use p.clone() for reuse. Formula::state reads a source, Formula::step receives the source, optional real action and target. The action is None on a synthetic step. For a nonstuttering predicate require the selected observations to change.

| TLA+ or LTL | Rust |
|---|---|
| []P | p.always() |
| <>P | p.eventually() |
| []<>P | p.eventually().always() |
| <>[]P | p.always().eventually() |
| P ~> Q | p.leads_to(q) |
| P implies Q | p.implies(q) |
| not P, P and Q, P or Q | !p, p.and(q), p.or(q) |
| strong until, release, weak until | p.until(q), p.release(q), p.weak_until(q) |
| X P | p.next() observes every step including stutters |
| finite universal or existential | Formula::all or Formula::any over an iterator of formulas |

For per-process obligations use (0..n).map with move closures capturing the index. For example, `Formula::all((0..n).map(|i| Formula::state("served", move |s: &State| s.served[i]).eventually().always()))`. Construct a separate Fairness for each process if each needs service. A single class for all processes allows starvation of one. A class may overlap others. Fairness::weak and strong take a name and a three-argument predicate, such as |s, a, t| s.owner != t.owner && a.node == i. Derived enabledness scans all valid outgoing edges before temporal filtering. Override with `.enabled(move |s| s.ready[i])` only if this is the intended assumption. A mismatched predicate can make some prefixes unfair or remove every behavior.

Mode::Tlc allows silent stuttering everywhere. Without fairness a request can then remain pending forever even when its only explicit successor completes it. Mode::Terminal allows implicit stutter only at dead ends. See [semantics](semantics.md) and [TLC translations](../../validation/README.md).

## Limits and diagnostics

Predicates in a formula must be pure and must not panic on any reachable state, since all are evaluated on the whole graph first.

Limits supports depth in transitions from any initial, distinct states, completed edges, logical graph bytes, product nodes and edges, an absolute Instant deadline and an `Arc<AtomicBool>` cancellation flag. Set a flag once and leave it set. A depth limit is sufficient if every successor beyond it is already known. A tighter cap returns a reason. The byte estimate counts state, row, parent and edge values, excluding dynamic payloads, allocation slack, temporary rows, equality index, search scratch and product. It is not an RSS cap. Use external process limits for untrusted workloads. Deadline/cancellation polling is cooperative and cannot interrupt one long model callback or every internal SCC operation. A killed process, panic or failed allocation is not a verdict. Formula depth over 256 can be rejected. Keep product budgets small initially. Limits apply to the selected algorithms. The explicit product budgets apply to check, not direct graph queries.

A false within_boundary is always an incomplete search. To verify a restricted environment, define a separate model that deliberately omits inadmissible steps and identify the restriction. The actor test exact_ping_pong documents this distinction. A proof over an abstraction additionally requires a soundness argument appropriate to the property and fairness. Random simulation, fingerprint-only exploration and bounded non-discovery do not imply exhaustive verification.

## Inspect an execution

The prefix is followed by a nonempty loop for temporal failures. A terminal miss has a one-step silent loop. Use g.replay to regenerate Rust transitions, g.fair to check the assumptions and g.holds to evaluate the formula on that word. g.trace_json exports a display record. In Explorer open **Import temporal trace** and select target/wireless-2.json. The import displays the prefix and repeating walk separately. It does not change the running exploration. Treat display text as untrusted. See [evidence](evidence.md) for the machine schema.

## Larger models and independent checks

See [scaling](scale.md) for disk exploration, restart, guarded processes and parallel queries. The [Lean pilot](../../certification/README.md) shows how to independently check bounded commit safety, progress, a blocking trace and rejection evidence for a supplied product.

To have the same LTL queries decided by a checker that is verified in Lean, alone or next to the Rust engine, see [the Lasso backend](lasso.md).
