# A second LTL engine

[Lasso](https://github.com/verse-lab/Lasso) is an LTL model checker written and proved correct in Lean 4. With the feature `temporal-lasso` the queries of `Graph::check` can be decided by the default Rust engine, by Lasso, or by both. The default engine is [proved correct as well](verified.md), so you do not need Lasso for a verified answer. Its use is a second opinion: the two share no code, no algorithm and no proof. You write one Stateright model, explore it once, and use the same `Formula` and `Fairness` values with each. No Lean knowledge is needed.

```text
                Model ── Graph::explore ──▶ Graph        one exploration, one set of predicates
                                             │
               ┌─────────────────────────────┴──────────────────────────────┐
               ▼                                                            ▼
   Rust engine, in process                              predicate values, then worker process
   verified kernel, own search                          Lasso's translation, Lasso's search
               │                                                            │
               └────────────▶ validate counterexample in Rust ◀─────────────┘
                                             │
                                     Verdict and report
```

| Backend | Who decides | Use it for |
|---|---|---|
| `Backend::Rust`, the default | the Rust engine, exactly as `Graph::check` | everyday work |
| `Backend::Lasso` | Lasso alone. Rust supplies the graph and validates counterexamples | an answer that does not rest on the Rust engine, and often a faster counterexample |
| `Backend::Both` | both. A conclusion requires agreement | a differential check of either engine |

## Five minutes

You need Rust 1.90 or later, git, and either [elan](https://github.com/leanprover/elan) or, on x86-64 Linux, curl, tar and zstd. Build the worker once.

```sh
git clone https://github.com/ANRGUSC/stateright-tl
cd stateright-tl
integration/lasso-worker/setup.sh
```

This fetches pinned sources of Lasso and its dependencies, and Lean 4.36.0 unless elan has it. It builds them, checking all proofs, and installs one executable of 85 MB below `~/.local/share/stateright-lasso`. Expect about six minutes on two cores, plus a 600 MB download if there is no elan. The build directory is temporary. Afterwards neither Lean nor the network is used.

```sh
cargo run --features temporal-lasso --example backends -- --backend both
```

```text
F delivered under weak fairness: Violated, 0 steps then a cycle of 2
  rust  Violated, 0 steps then a cycle of 2 (0.151 ms)
  lasso Violated, 0 steps then a cycle of 2 (47.813 ms)
#0 Idle
Repeat forever
#0 --Wait--> #1 Backoff
#1 --Retry--> #0 Idle
```

Delivery is possible whenever the sender is idle, but not while it backs off, so weak fairness permits a run that never delivers. With `--fairness strong` both engines verify the property. Choose `--backend rust|lasso|both`, and add `--json` for a machine-readable report. The [source](../../examples/backends.rs) is a template for your own program.

## In your crate

```toml
[dependencies]
stateright = { git = "https://github.com/ANRGUSC/stateright-tl", features = ["temporal-lasso"] }
```

The feature adds Rust code only. A build needs no Lean, and a program that uses only the Rust backend never starts a process. Run `setup.sh` from the same revision of this repository as the dependency.

```rust,no_run
use stateright::{Model, temporal::*};
# struct Retry;
# impl Model for Retry {
#     type State = bool;
#     type Action = bool;
#     fn init_states(&self) -> Vec<bool> { vec![false] }
#     fn actions(&self, done: &bool, out: &mut Vec<bool>) { if !done { out.extend([false, true]); } }
#     fn next_state(&self, _: &bool, delivered: bool) -> Option<bool> { Some(delivered) }
# }
let model = Retry;
let graph = Graph::explore(&model, Mode::Tlc, Limits::default()).unwrap();
let fairness = [Fairness::weak("delivery", |_, a: &bool, _| *a)];
let done = Formula::state("done", |s: &bool| *s);
let property = done.clone().eventually();

let rust = graph.check(&property, &fairness); // as before
let lasso = graph.check_with_backend(&property, &fairness, Backend::Lasso);
let both = graph.check_with_backend(&property, &fairness, Backend::Both);
assert_eq!(both.verdict, Verdict::Verified);
println!("{both}");

// Several formulas: start one worker, send the graph once, evaluate each predicate once.
let mut session = graph
    .assuming(&fairness)
    .with_backend(Backend::Both, LassoOptions::default())
    .replaying(); // also replay counterexamples on the model
for p in [property, done.clone().always().eventually(), done.always()] {
    let report = session.check(&p);
    if let Some(trace) = report.trace() {
        println!("{}", graph.display(trace).unwrap());
    }
}
```

`Session::check_with` picks another engine for one query. `session.warm_up()` starts the worker early. `LassoOptions` sets the executable, a time limit per query, and where to save records of disagreements.

## Reading a report

`report.verdict` is an ordinary `Verdict`. `report.rust` and `report.lasso` hold each engine's own verdict, times and, for Lasso, the versions of the worker and the reason for a failure.

| Rust | Lasso | `Backend::Both` |
|---|---|---|
| Verified | Verified | Verified |
| Violated | Violated | Violated, with the trace found by Rust. The other one is in `report.lasso` |
| no fair behavior | no fair behavior | `Inconclusive(NoFairBehavior)` |
| two different conclusions | | Inconclusive, `consensus` is `Disagree` |
| at least one inconclusive | | Inconclusive, `consensus` is `Incomplete` |

A violation by either engine is returned only after `Graph::fair` and `Graph::holds` have accepted its trace: it starts in an initial state, follows existing steps, closes a nonempty cycle, satisfies every fairness assumption and refutes the formula. With `replaying()` it must also pass `Graph::replay`. A trace that fails is an error of the backend, not a violation. The engines often return different traces for the same violation.

If no run satisfies the fairness assumptions, every property holds vacuously. Lasso looks for such a run itself before it reports Verified, once per session, and `fair_run` shows it.

Asking for Lasso and not getting it is never papered over. A missing or crashed worker, a timeout, an invalid answer or an unsupported query is Inconclusive. The Rust engine never stands in.

## When something goes wrong

| Message | What to do |
|---|---|
| `no Lasso worker` | Run `integration/lasso-worker/setup.sh`, or name a worker with `STATERIGHT_LASSO` or `LassoOptions::executable`. A name that is set must be right. There is no search of the `PATH` |
| `incompatible Lasso worker` | The worker was built from another version of this repository. Run `setup.sh` from the version your crate uses. Several versions can be installed side by side |
| `did not start` | The file is not executable or is built for another machine |
| `stopped`, with a signal or an exit status | The worker crashed or was killed, often for lack of memory. Its last output is quoted. The next query of the session starts a new one |
| `Timeout` | Raise `LassoOptions::timeout` or `Limits::deadline`. Without either Lasso may run as long as it likes |
| `not supported` | See the next section |
| `predicate … is not a function of its arguments` | A predicate gave two answers for one step. Remove its hidden state |
| `the engines disagree` | One of them, or the bridge, has a bug. Set `LassoOptions::bundles` to a directory, run the query again and please report the record |

A record holds the graph as numbers, predicate values, names of predicates and classes, versions, the path of the worker and both outcomes, but no states or actions. Look at the names and the path before you share it. `stateright-lasso < request.bin > response.bin` repeats the query.

To uninstall, delete `~/.local/share/stateright-lasso`, or the directory below `XDG_DATA_HOME` if that is set.

## What is supported

Every `Formula` and every combination of `Fairness` classes, with and without `enabled`, on an in-memory `Graph` in either mode, except as follows.

* Refused before anything runs: a formula of depth over 256, a formula with more than 16,384 nodes once shared subformulas are written out, and a graph with a limit on `bytes`, `product_nodes` or `product_edges`. Lasso has no equivalent of these limits. Explore without them, and bound the worker with a time limit and the memory limits of your system.
* A deadline, timeout or cancellation stops the worker, usually within about 10 ms and later while a large graph is being sent. It also stops the evaluation of predicates and the validation of counterexamples, though not a single call of a predicate, nor the fairness check and the replay of a counterexample, which take time proportional to its length. There is no default time limit, as with the Rust engine.
* `check_parallel`, CTL, CTL\*, `DiskGraph`, `properties` and the specialized searches use the Rust engine only.
* Predicates must be pure. The session evaluates each once per state or step and reuses the values, looking again only along counterexamples. So clone a `Formula` to reuse its atoms rather than building it again.
* Tested on x86-64 Linux with glibc. On other systems with elan `setup.sh` is expected to work but has not been tried. Windows is not supported.

## What it costs

A session starts its worker in 35 ms or more, then a small query takes well under a millisecond longer than Lasso's own time. For a single query on a small model the Rust engine is hundreds of times faster. On the large graphs [measured here](../../integration/lasso-worker/results/README.md) Lasso took 6 to 7 times as long as Rust to verify. It explores the product on demand, so it finds many violations in milliseconds where Rust needs a third of a second, but is slower where the violation comes late.

Three things can make Lasso slow, so set a timeout for unattended runs.

* **Long cycles.** Time to extract a run grows with the square of the length of its cycle. That run is the counterexample of a violated property. For a property that holds under fairness it is the fair run that shows the assumptions can be met. On a ring of 32,000 states, where the only cycle visits them all, it takes about 10 seconds either way, and minutes to hours on a ring of a million. This is in Lasso itself.
* **Parallel steps that the query separates.** Each distinct pattern of step predicates among steps with the same two ends costs a copy of the target state and its row, so a thousand patterns on one state took 0.8 seconds and four thousand 22 seconds. Steps the query does not tell apart cost nothing.
* **The formula.** See below.

Both engines translate the formula to an automaton first, which can take exponential time. Among 1,000 random formulas with up to 16 distinct predicates, on graphs of at most six states, four took Lasso over a second and one took it 22 seconds, against 3.5 seconds for an unoptimized build of the earlier Rust engine. Set a timeout if you generate formulas.

The worker holds its own copy of the graph and peaks at 64 MB for a small model.

## What is proved, and what you still trust

Lasso's theorems say that its answer is right for the labelled graph it is given. [Bridge.lean](../../integration/lasso-worker/Bridge.lean) carries that over to the graph and predicate columns the worker has decoded, including fairness, feasibility and parallel steps. The rest is tested, not proved:

* your model, its exploration by Rust, and the finiteness and stability assumptions in [semantics.md](semantics.md)
* the evaluation of your predicates, which both engines share in effect: a wrong predicate is wrong for both
* encoding in Rust and decoding in Lean
* the executable itself. It reports the digest of its own sources, which reveals an old build but no tampering. Someone who can set `STATERIGHT_LASSO` or replace the installed file can make it answer anything, also a false `Verified`
* the Lean compiler and runtime, the C toolchain, the operating system
* for a violation much less: Rust checks the trace against the original predicates

The default engine rests on [other proofs](verified.md): its Rust source is translated to Lean and proved, which leaves the translation, `rustc` and the adapter `lower.rs` to trust. `Backend::Both` therefore guards against mistakes in what each side does not prove. Agreement does not show that the input is right. It is a different thing from the [certificates](../../certification/README.md), which check the evidence of single runs.

The [protocol specification](../../integration/lasso-worker/PROTOCOL.md) has the exact correspondence between Rust and Lean, and the [integration README](../../integration/lasso-worker/README.md) the tests, provenance and licenses.
