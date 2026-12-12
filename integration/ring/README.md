# Can a token ring recover every time and still never stabilize?

**Yes.** In a three-node ring, a reset of B's register can turn one token owner into three. The ring always recovers in this model. If resets keep happening, it can lose exclusive ownership again and again. If resets eventually stop, exclusive ownership eventually lasts.

[Protocol source](https://github.com/ANRGUSC/espnow-protocols-rust/blob/f54dda2aa9d5f9e83ceffd600c61083a43621aaf/protocols/stabilizing-ring/src/transition.rs) · [Rust adapter](model.rs) · [Temporal checks](check.rs) · [Actual stdout](sample/output.txt) · [Generated Rust replay](sample/replay.rs) · [Explorer JSON](sample/trace.json)

## What each check tells us

A node owns a token when its protocol update is enabled. Let P mean exactly one owner. The owner may change as the token circulates.

| Question on every execution | Temporal formula | No resets | B may reset repeatedly |
|---|---|---|---|
| Does the ring reach one owner at least once? | F P | Verified | Verified |
| Does it keep returning to one owner? | GF P | Verified | Verified |
| Does it eventually keep exactly one owner? | FG P | Verified | **Violated** |
| On executions with finitely many resets, does it stabilize? | (FG no_reset) ⇒ (FG P) | Verified | Verified |

The last check permits an arbitrary finite number of resets. It places no deadline on the final reset. It uses the same 63-transition graph as the failure immediately above it.

### What changes relative to upstream?

We compiled [the same model](model.rs) against three checkouts. See [the baseline driver](baseline.rs) and [captured results](sample/output.txt).

* [Stateright 0.31.0](https://github.com/stateright/stateright/tree/ab8c8be9341505e0f71edbe5dd88ed275bd976a4) reported no range or eventual-arrival violations in either search order. Arrival alone permits losing the token guarantee forever after one good state.
* [PR #94](https://github.com/stateright/stateright/pull/94) also reported no violation of `Property::leads_to("recurrence", |_, _| true, |_, s| legitimate(s))` in BFS or DFS. That answer is correct even on the counterexample below. Every split ends. The [PR comparison](../../technical-report/maintainers/) explains which proposals #94 includes and how #92 differs from that stack.
* **Stateright-TL** checks the last two rows directly. The API distinguishes recovery from lasting recovery and lets a condition on reset **actions** qualify a guarantee about **states** on the same execution.

The comparison concerns direct properties of this unchanged model. A protocol-specific argument or added monitor could establish more. For example, one could prove closure under normal steps separately. The [paired-model experiment](../../technical-report/maintainers/agreement.rs) tests all 96 instances of the five PR constructors on a separate three-state example.

## From Rust to a failing execution

The adapter calls the same `next_register` as the protocol's [RingNode::activate](https://github.com/ANRGUSC/espnow-protocols-rust/blob/f54dda2aa9d5f9e83ceffd600c61083a43621aaf/protocols/stabilizing-ring/src/lib.rs). The adapter supplies the predecessor value from the current state. The protocol decides whether a move is enabled and what value to write.

```rust
let p = Formula::state("one owner", legitimate);
let recurring = p.clone().eventually().always();
let stable = p.always().eventually();
let normal = Formula::step("no reset", |_, a, _| a != Some(&Step::ResetB));
let quiet = normal.always().eventually();
let recovery = quiet.clone().implies(stable.clone());
```

In the [full ten-step loop](sample/output.txt), the prefix is empty because every register triple is a legal starting state. Here is the first reset and its recovery. The digits label A, B and C in order.

| Step | Registers after step | Enabled nodes |
|---|---|---|
| C copies B | [1, 1, 1] | A |
| B resets to zero | [1, 0, 1] | A, B, C |
| A advances | [2, 0, 1] | B, C |
| B copies A | [2, 2, 1] | C |

Stateright-TL checks the loop against the model and evaluates both properties on that loop. [The example exporter](check.rs) turns the typed witness into [a Rust program](sample/replay.rs) and saves the library's [JSON trace](sample/trace.json). The replay program calls the original update function without invoking a model checker. It checks each successor, cycle closure and visits to both one-owner and multiple-owner states. Repeating this closed cycle explains why GF P holds on it and FG P fails.

## Run it

From the Stateright-TL root, with Git, Python 3 and Rust 1.90, use a separate directory for the external protocol source. Its [license](https://github.com/ANRGUSC/espnow-protocols-rust/blob/f54dda2aa9d5f9e83ceffd600c61083a43621aaf/LICENSE) is PolyForm Noncommercial 1.0.0. The example keeps that code outside this repository.

```sh
work=$(mktemp -d)
git clone https://github.com/ANRGUSC/espnow-protocols-rust.git "$work/protocols"
git -C "$work/protocols" checkout --detach f54dda2aa9d5f9e83ceffd600c61083a43621aaf
python3 integration/ring/run.py "$work/protocols"
```

The command builds a temporary Cargo project under `target/ring/tl`, writes `trace.json` and `src/bin/replay.rs` there, then compiles and executes the replay. Run it again without searching with

```sh
cargo run --manifest-path target/ring/tl/Cargo.toml --target-dir target --bin replay
```

To repeat the upstream and PR runs as well, continue in the same shell.

```sh
git clone https://github.com/stateright/stateright.git "$work/base"
git -C "$work/base" checkout --detach ab8c8be9341505e0f71edbe5dd88ed275bd976a4
git -C "$work/base" fetch origin refs/pull/94/head
git -C "$work/base" worktree add --detach "$work/pr94" 6805536782f94639179e271ea56934424d7a2c3f
python3 integration/ring/run.py "$work/protocols" --upstream "$work/base" --pr94 "$work/pr94" > "$work/output.txt"
diff -u integration/ring/sample/output.txt "$work/output.txt"
```

## Scope

All 27 triples of three registers modulo three are initial. A is the distinguished node. Each step executes one enabled direct-read update or resets B's nonzero register to zero. There are 45 normal edges and 18 optional reset edges. Terminal completion adds no loops because the model has no deadlocks. The scheduler has no fairness constraints. Disabled activations and idle ticks are excluded. The reset is an injected environment event. The result covers this direct-read model, leaving wireless caches, sequence numbers, packet loss and timer scheduling outside the experiment.
