# Optional event-handler integration

The adapter calls the unmodified protocol-api Protocol::on_timed_event interface, including the default delegation to on_event. It depends on [espnow-protocols-rust at f54dda2](https://github.com/ANRGUSC/espnow-protocols-rust/tree/f54dda2aa9d5f9e83ceffd600c61083a43621aaf). The external crates declare PolyForm-Noncommercial-1.0.0. Read their license before use. No external protocol source is vendored or linked into the core library.

```sh
git clone https://github.com/ANRGUSC/espnow-protocols-rust ../protocol-source
git -C ../protocol-source checkout --detach f54dda2aa9d5f9e83ceffd600c61083a43621aaf
python3 integration/handlers/run.py ../protocol-source
# For the optional mutation comparison also set TLC_JAR as in validation/README.md
python3 integration/handlers/run.py ../protocol-source --mutate
```

Use a clean checkout. The launcher checks the commit and tracked differences, builds a separate crate under target and leaves the checkout unchanged. Opaque node objects are reconstructed by deterministic replay of the complete local timed input history. Only the newest input's effects are enqueued. This can distinguish equivalent states and grows with history. These demos have a finite number of inputs by construction. This representation is unsuitable for an unbounded periodic timer. See examples/wireless.rs for a recurrent model with finite state.

The environment starts all nodes at time zero. It orders events by due time, explores all ties and gives each frame one millisecond transit. Frames are authentic, with no duplication by the channel. Loss is a nondeterministic per-recipient choice up to the stated budget. All timers fire when serviced. No CPU crashes, resets, forged frames, clock drift, contention, jitter or hardware queues are modeled. Mode::Tlc with WF of processing or dropping any pending event excludes indefinite scheduler stuttering. The finite workload makes this sufficient. Without it even the reliable examples have a silent counterexample. These are bounded scenarios for actual code, not deployment guarantees.

* CoAP uses A and B, the demo exchange 7 and value 23. Reports instrument completion and effect count. Check at most one effect, no completion before the effect, and eventual persistent completion with exactly one effect. A single loss is recoverable. Budget ten allows retry exhaustion.
* Two-phase commit uses coordinator C and P/Q/R with all eight willingness patterns and direct unicast. Every recorded decision must equal unanimity and cannot change. All eventually decide without drops. Dropping a decision can leave a prepared participant blocked.
* Election uses A–B–C and fixed samples 0, 1, 2. Check monotone candidates at least as strong as the node itself, valid IDs and only C reported under reliable communication. Check stable unanimous reports separately. An isolated lost announcement can defeat agreement. Provisional local candidates are not globally exclusive leadership. These one-shot announcements offer no guarantee for arbitrary topology changes.
* AODV uses A–B–C and one discovery from A to C. Walk every installed next-hop chain for each destination to check for cycles. Require stable A→B→C discovery. A dropped request or reply can defeat progress. This excludes mobility, expiry and multiple concurrent discoveries.

The negative control copies the sources into a temporary directory and suppresses the last participant notification only in the coordinator decision loop. Rust checks all vote vectors. The exported TLC comparison uses the unanimous yes slice. Safety passes while FG(all decided) fails with and without service fairness. The TLC models consume the affected graph, so this validates the checker on the same mutant rather than an independent implementation of two-phase commit.
