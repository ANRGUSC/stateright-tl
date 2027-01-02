[![chat](https://img.shields.io/discord/781357978652901386)](https://discord.gg/JbxGSVP4A6)
[![crates.io](https://img.shields.io/crates/v/stateright.svg)](https://crates.io/crates/stateright)
[![docs.rs](https://docs.rs/stateright/badge.svg)](https://docs.rs/stateright)
[![LICENSE](https://img.shields.io/crates/l/stateright.svg)](https://github.com/stateright/stateright/blob/master/LICENSE)

# Stateright-TL

ANRG at USC maintains this research fork of [Stateright](https://github.com/stateright/stateright) to develop temporal verification for executable Rust models. Our goal is to contribute the features upstream in independently reviewable patches. The Rust crate keeps the name `stateright`.

[Try symbolic safety checking with Manyan](#symbolic-safety-checking-with-manyan) for bounded invariant checks and replayable counterexamples.

## Model check code in other languages with Stateright Frontends

**Use [Stateright Frontends](https://github.com/ANRGUSC/stateright-frontends) to run Stateright-TL as a model-checking backend for code written in Go, C, C++, Java, Python, JavaScript and TypeScript.** Blood and Rattle frontends are also available. You do not need to translate the implementation into Rust: write a finite-state verification harness using the client library in your language. Call your implementation's transition functions and enumerate initial states, enabled actions, successor snapshots, properties and fault or fairness choices. The frontend communicates with the Stateright-TL executable over a versioned protocol, and returns verdicts and concrete counterexamples that can be replayed in the original language.

- [Frontend repository, language examples and installation](https://github.com/ANRGUSC/stateright-frontends)
- [Interactive tutorials and language documentation](https://anrgusc.github.io/stateright-frontends/)
- [Standalone TLA+ specification frontend](https://github.com/ANRGUSC/stateright-frontends/tree/main/tla)

From a Stateright Frontends checkout, install the TL executable with `cargo install --locked --path engine`, add Cargo's bin directory to PATH, and select `backend="stateright-tl"` in Python (or the corresponding language-specific option). For example:

```sh
python3 -m pip install ./python
python3 python/channel.py stateright-tl Terminal 4 0
```

With Stateright-TL selected, the frontends support state invariants, reachability, recovery, general LTL and CTL* with supported weak and strong fairness assumptions. The standalone TLA+ tool can also check existing TLA+ specifications. An executable harness describes the finite behavior being checked; the result is not a proof of arbitrary source code or unmodeled environment behavior. The Lean proofs apply to the stated kernel and decision-loop scope, not to every frontend or adapter.

## Symbolic safety checking with Manyan

**Symbolic checking is opt-in.** Use the separate `srtl-symbolic` CLI or the
Rust API in [integration/symbolic](integration/symbolic) to ask whether any
input sequence can reach a bad state. The usual SRTL temporal checker and
Stateright Frontends do not automatically invoke Manyan. Keep using the
temporal checker for LTL, CTL, CTL* and fairness.

**Inside the symbolic checker, `auto` selects a backend.** For a wide input
domain, SRTL can encode the transition rules and safety condition for
[Manyan](https://github.com/soasme/manyan) instead of enumerating every input
at each state. Small searches often use Rust breadth-first search (BFS).
SRTL replays candidate counterexamples against the Rust transition model.

### Try Manyan on Linux

Start at the repository root with Git, GCC and stable Rust installed.
This builds the [CI-pinned version](.github/workflows/symbolic.yml) of Manyan
(0.40.2) in a temporary directory. Keep the same shell for the examples.

```sh
tools_dir=$(mktemp -d)
git clone --depth 1 --branch v0.40.2 https://github.com/soasme/manyan.git "$tools_dir/src"
export MANYAN="$tools_dir/manyan"
(cd "$tools_dir/src" && gcc -O2 -std=c11 manyan-cli.c manyan.c manyan-std.c manyan-comp.c -lm -pthread -o "$MANYAN")
"$MANYAN" --version

cd integration/symbolic
cargo build --release --locked --bin srtl-symbolic
target/release/srtl-symbolic auto raft 2048 6
target/release/srtl-symbolic manyan raft 2048 6
```

Both commands check the same Raft component with 2,048 possible inputs
per step and a bound of six steps. The first lets SRTL choose. The second
forces Manyan. With only `MANYAN` set, both examples should report
`"verdict":"safe_through"`. Look at `attempts` in the JSON for the backend
and selection reason.

Now introduce a deliberate fault. This command should exit with code 1
and print `"verdict":"violation"` with a replayed witness in `inputs`.

```sh
target/release/srtl-symbolic manyan raft 2048 6 mutant
```

### Choose a solver and interpret the result

```text
srtl-symbolic auto|manyan|z3|bfs raft|reno|ring CHOICES DEPTH [ok|mutant] [timeout_ms]
```

| Mode | What runs |
|---|---|
| `auto` | Tries a cheap counterexample probe when applicable, then selects among configured solvers and BFS. Can fall back after an inconclusive attempt. |
| `manyan` | Uses Manyan for bounded checking. Set `MANYAN` to its executable path. |
| `z3` | Uses the bounded bit-vector encoding. Set `Z3` to the Z3 executable path. |
| `bfs` | Explores states explicitly in Rust. No external solver is required. |

Optionally set `SPOCK` to the native Spock executable to enable induction
in `auto`. Depending on the model, CPU capacity and memory headroom, SRTL
can try induction first or run it alongside bounded checking. See
[resource thresholds and overrides](integration/symbolic/DISPATCH.md).

| JSON verdict | Exit | Meaning |
|---|---:|---|
| `safe_through` | 0 | No violation was found at any step through the requested depth. Later steps remain unchecked. |
| `proved` | 0 | Spock established the invariant by induction for all depths of the translated model. |
| `violation` | 1 | The inputs reproduce a bad state in the Rust model. |
| `unknown` | 2 | The check was inconclusive. Inspect the error and attempts. Invalid arguments also exit 2. |

The built-in examples model individual components. To check your own
component, express its initial state, input choices, transition expressions
and bad-state predicate as a Rust `Problem`. Call `Problem::dispatch` for
automatic selection including optional induction, or `Problem::check` for
bounded checking. See the [modeling guide](integration/symbolic/README.md)
and [worked Rust models](integration/symbolic/src/workloads.rs).

## Lean-verified LTL and fairness checker

Does every request eventually receive a response if a continuously enabled worker gets a turn? The serial `Graph::check` now answers linear temporal logic (LTL) queries under weak and strong fairness using a [Rust kernel](src/temporal/kernel.rs) translated to Lean with Charon and Aeneas. Crate users need only Rust.

* **`Verified`** means every fair execution satisfies the formula. With fairness assumptions, a fair execution also exists.
* **`Violated(trace)`** gives a fair counterexample. Repeat its cycle forever to obtain an execution that violates the formula.

The proofs assume that the input tables represent the graph, formula and fairness classes correctly. Graph exploration, table construction, multiworker search and the default CTL/CTL* algorithms are outside this kernel proof. Checks can return an inconclusive result. Predicates must be deterministic and safe on every reachable state or step, including silent steps.

[Verification guide](docs/temporal/verified.md) · [Formal semantics](verification/lean/Proofs/Spec.lean) · [Lean theorems](verification/lean/Proofs/Main.lean) · [Reproduce the proofs](verification/README.md)

## Lean verification of Rust CTL and CTL* decision loops

A worker can always have a route to success (**AG EF success**) even when one execution retries forever (**AF success** fails). Stateright-TL checks both claims on the completed graph.

* **CTL.** [Lean proves](verification/CTLBridge.lean) that the translated Rust existential and universal until loops pop each state at most once. Under the storage and polling contracts, a completed run gives the fixed-point labels and valid discovery ranks. Use [`ctl_certificate`](docs/ctl.md#checking-a-ctl-result-independently) to check a small instance independently.
* **Fair CTL\*.** [Lean connects](verification/lean/Proofs/StarStep.lean) the translated batch loop, witness decisions, row comparison and initial verdict to nested fair-path semantics. A feasible failing initial state takes priority over another initial state with no fair continuation.
* **Auditing the optimized search.** Use [`check_audited_ctl_star`](docs/ctl-star.md#auditing-the-shared-search) for a verdict or `audited_ctl_star_labels` for all states. Both check each existential row against the serial kernel before reuse. This catches errors that an enclosing formula could mask. A disagreement makes the verdict inconclusive.

The [proof map and benchmarks](verification/BRANCHING.md) explain the assumptions on graph construction, pure predicates, storage and batch adapters. The optimized shared search itself remains outside the proof. On completed graphs without fairness assumptions, [the CTL embedding](verification/BranchLink.lean) preserves truth at every state.

## Working with this fork

**Develop on [`temporal`](https://github.com/ANRGUSC/stateright-tl/tree/temporal), the default branch.** Each push [fast-forwards](.github/workflows/mirror-temporal.yml) [`temporal-rebased`](https://github.com/ANRGUSC/stateright-tl/tree/temporal-rebased) to the same commit. Send changes to `temporal`. If the branches diverge, the workflow stops to preserve independent commits.

The fork includes upstream through [`5cea78f`](https://github.com/stateright/stateright/commit/5cea78f232c199244bf50dcc12b5f1c420b49060). BFS, DFS and the optional exact graph support weak and strong fairness, leads-to and `always_reachable` (CTL `AG EF`). The in-memory temporal graph also supports [nested CTL](docs/ctl.md) and [CTL*](docs/ctl-star.md) over state predicates. CTL* can ask whether one execution visits two checkpoints infinitely often while keeping an escape route available at every step. With [fairness](docs/ctl-star.md#fairness) it can also ask whether the system can always reach a point after which progress is inevitable.

Use [audited symmetry reduction](docs/symmetry.md) to explore interchangeable replicas. The [history checkers](docs/history.md) test completed register operations, session guarantees and versioned transactions. These checks depend on the observations and fault choices supplied by the model.

For reproducibility, [`master`](https://github.com/ANRGUSC/stateright-tl/tree/master) holds upstream 0.31.0. The original [`temporal` snapshot](https://github.com/ANRGUSC/stateright-tl/commit/0dd29efec94915701699186725b6426235737f91) and [rebased snapshot](https://github.com/ANRGUSC/stateright-tl/commit/045dbc2ac9237a65071793c9524f23d5794a88a5) remain in the history. Use the revisions pinned in the reports to reproduce earlier results.

[Technical report, second edition (PDF)](technical-report/stateright-tl-second-edition.pdf) · [LaTeX source](technical-report/stateright-tl-second-edition.tex) · [Validation results](STATUS.md)

[Maintainer paper (PDF)](technical-report/maintainers/stateright-maintainers.pdf) · [Source, comparison scripts and raw results](technical-report/maintainers/)

**[Try the Rust token-ring example](integration/ring/)**. A node resets, three nodes can claim the token, and the ring recovers. Can this happen forever? Compare the [actual output from upstream, PR #94 and Stateright-TL](integration/ring/sample/output.txt), then run the [generated Rust replay](integration/ring/sample/replay.rs) against the protocol implementation.

**[See the Malachite BFT evaluation](integration/malachite/)**. Three unmodified Rust consensus drivers from [Malachite](https://github.com/circlefin/malachite), an industry implementation of BFT consensus, run against one Byzantine validator. No bug was found in Malachite. Agreement and validity hold in all 17 configurations run so far, the largest with 1.7 million states. The temporal checks show what termination depends on: when the model leaves out the polka certificate that Malachite sends with a re-proposal, the checker returns a replayable run with no decision. The same model runs under upstream Stateright 0.31.0 and under a build with ten of its open pull requests merged, as [baselines](integration/malachite/README.md#baselines). The evaluation is partial: 17 of 33 planned configurations have run.

**What does Stateright-TL add beyond the upstream proposals?** [PR #94](https://github.com/stateright/stateright/pull/94) already checks that replicas recover after every disagreement. Stateright-TL can also ask whether they eventually agree **and stay in agreement**, even conditional on the network eventually staying connected. Stateright-TL adds general propositional LTL over Rust states and actions, a reusable graph with exact state identity, refinement mappings, disk-backed temporal search and selected Lean certificate checks.

The [maintainer paper](technical-report/maintainers/stateright-maintainers.pdf) compares all 11 proposals as of December 11, 2026, including the branching-time check that was then available only in the PR series. The [paired experiment](technical-report/maintainers/) shows where the fork and TLC distinguish two systems with identical answers to the PR’s state-property queries.

## Temporal verification

With the `temporal` feature, `Graph::explore` uses standard storage by default. For invariants and AG checks without fairness, opt in with `CompactGraph::explore`. See the [compact storage guide](docs/temporal/compact.md) for an example, benchmark instructions and when to convert back to a full graph.

The [work package report](STATUS.md) covers [disk and parallel exploration](docs/temporal/scale.md), [differential and mutation testing](validation/README.md) and [Lean certificate checking](certification/README.md). These are research features. The certificates cover a bounded model and supplied finite data.

`Graph::check` runs a decision procedure that is [proved correct in Lean](docs/temporal/verified.md) from its Rust source: `Verified` holds on every fair execution, and every counterexample is genuine. The proofs start at the explored graph. Whether the model matches the real system is not covered.

This branch adds an optional exact finite-state checker for existing Rust models. Start with [the migration guide](docs/temporal/guide.md), [results and limits](STATUS.md), [formal semantics](docs/temporal/semantics.md) and [reproduction instructions](validation/README.md).

```sh
cargo test --features temporal
cargo run --features temporal --example wireless
```

**A second opinion.** With the feature `temporal-lasso` the same LTL queries can be decided by [Lasso](https://github.com/verse-lab/Lasso), a separate model checker written and verified in Lean, by the default engine, or by both with a verdict only where they agree. One graph, one formula, one set of fairness assumptions, chosen at run time.

```sh
integration/lasso-worker/setup.sh   # once, builds the worker from pinned sources
cargo run --features temporal-lasso --example backends -- --backend both
```

See the [guide](docs/temporal/lasso.md) for use, costs and [what is proved and what is not](docs/temporal/lasso.md#what-is-proved-and-what-you-still-trust). The Rust engine stays the default and needs none of this.

The default build supports Rust 1.85. For the optional features use Rust 1.90 or stable, as tested in CI. Use `temporal::Graph` for exact state equality, compositional LTL, weak and strong fairness, replay and refinement mappings. Simulation checks sampled paths only.

## Stateright

Correctly implementing distributed algorithms such as the
[Paxos](https://en.wikipedia.org/wiki/Paxos_%28computer_science%29) and
[Raft](https://en.wikipedia.org/wiki/Raft_%28computer_science%29) consensus
protocols is notoriously difficult due to inherent nondeterminism such as message
reordering by network devices. Stateright is a
[Rust](https://www.rust-lang.org/) actor library that aims to solve this
problem by providing an embedded [model
checker](https://en.wikipedia.org/wiki/Model_checking), a UI for exploring
system behavior ([demo](http://demo.stateright.rs:3000/)), and a lightweight
actor runtime. It also features a linearizability tester that can be run within
the model checker for more exhaustive test coverage than similar solutions such
as [Jepsen](https://jepsen.io/).

![Stateright Explorer screenshot](https://raw.githubusercontent.com/stateright/stateright/master/explorer.png)

## Getting Started

1. **Please see the book, "[Building Distributed Systems With
   Stateright](https://www.stateright.rs)."**
2. A [video
   introduction](https://youtube.com/playlist?list=PLUhyBsVvEJjaF1VpNhLRfIA4E7CFPirmz)
   is also available.
3. Stateright also has detailed [API docs](https://docs.rs/stateright/).
4. Consider also joining the [Stateright Discord
   server](https://discord.gg/JbxGSVP4A6) for Q&A or other feedback.

## Examples

Stateright includes a variety of
[examples](https://github.com/stateright/stateright/tree/master/examples), such
as a [Single Decree Paxos
cluster](https://github.com/stateright/stateright/blob/master/examples/paxos.rs)
and an [abstract two phase commit
model](https://github.com/stateright/stateright/blob/master/examples/2pc.rs).

Passing a `check` CLI argument causes each example to validate itself using
Stateright's model checker:

```sh
# Two phase commit with 3 resource managers.
cargo run --release --example 2pc check 3
# Paxos cluster with 3 clients.
cargo run --release --example paxos check 3
# Single-copy (unreplicated) register with 3 clients.
cargo run --release --example single-copy-register check 3
# Linearizable distributed register (ABD algorithm) with 2 clients
# assuming ordered channels between actors.
cargo run --release --example linearizable-register check 2 ordered
```

Passing an `explore` CLI argument causes each example to spin up the Stateright
Explorer web UI locally on port 3000, allowing you to browse system behaviors:

```sh
cargo run --release --example 2pc explore
cargo run --release --example paxos explore
cargo run --release --example single-copy-register explore
cargo run --release --example linearizable-register explore
```

Passing a `spawn` CLI argument to the examples leveraging the actor
functionality will cause each to spawn actors using the included runtime,
transmitting JSON messages over UDP:

```sh
cargo run --release --example paxos spawn
cargo run --release --example single-copy-register spawn
cargo run --release --example linearizable-register spawn
```

The `bench.sh` script runs all the examples with various settings for
benchmarking the performance impact of changes to the library.

```sh
./bench.sh
```

# Features

Stateright contains a general purpose model checker offering:

- Invariant checks via `always` properties.
- Nontriviality checks via `sometimes` properties.
- Liveness checks via `eventually` and `leads_to` properties,
  with support for weak and strong fairness assumptions.
- Reachability checks via `always_reachable` properties, such as
  verifying that a system can always be reset.
- A web browser UI for interactively exploring state space.
- [Linearizability](https://en.wikipedia.org/wiki/Linearizability)
  and [sequential consistency](https://en.wikipedia.org/wiki/Sequential_consistency)
  testers.
- Support for symmetry reduction to reduce state spaces.

Stateright's actor system features include:

- An actor runtime that can execute actors outside the model checker in the
  "real world."
- A model for lossy/lossless duplicating/non-duplicating networks with the
  ability to capture actor message
  [history](https://lamport.azurewebsites.net/tla/auxiliary/auxiliary.html) to
  check an actor system against an expected consistency model.
- Pluggable network semantics for model checking, allowing you to choose
  between fewer assumptions (e.g. "lossy unordered duplicating") or more
  assumptions (speeding up model checking; e.g. "lossless ordered").
- An optional network adapter that provides a lossless non-duplicating ordered
  virtual channel for messages between a pair of actors.

In contrast with other actor libraries, Stateright enables you to [formally
verify](https://en.wikipedia.org/wiki/Formal_verification) the correctness of
your implementation, and in contrast with model checkers such as TLC for
[TLA+](https://lamport.azurewebsites.net/tla/tla.html), systems implemented
using Stateright can also be run on a real network without being reimplemented
in a different language.

## Contributing

We welcome contributions, including AI-assisted work. See [CONTRIBUTING.md](CONTRIBUTING.md) for project-specific starting points and review guidelines.

Please fork [ANRGUSC/stateright-tl](https://github.com/ANRGUSC/stateright-tl/fork) to contribute to this research fork. All contributions are shared under an MIT license unless explicitly stated
otherwise in the pull request.

## License

Stateright is copyright 2018 Jonathan Nadal and other
[contributors](https://github.com/stateright/stateright/graphs/contributors).
It is made available under the MIT License.

To avoid the need for a Javascript package manager, the Stateright repository
includes code for the following Javascript dependency used by Stateright
Explorer:

- [KnockoutJS](https://knockoutjs.com/) is copyright 2010 Steven Sanderson, the
  Knockout.js team, and other contributors. It is made available under the MIT
  License.
