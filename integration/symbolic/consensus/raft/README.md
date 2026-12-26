# Full Raft example

Run in this directory from the repository checkout.

```sh
cargo test --release --locked
bash run.sh /tmp/graphs
# Individual case: servers, maximum steps, mode, state cap, output file
target/release/srtl-raft-export 2 6 normal 200000 /tmp/raft.json
```

The build script includes the model and native property definitions from
[examples/raft.rs](../../../../examples/raft.rs) before the example CLI.
The exporter retains all actor state, election and replication timers,
messages, votes, broadcasts, logs and crashes. Each actor issues its own
initial broadcast. The model uses the example's unordered nonduplicating
network and its configured crash allowance. Each event takes one step.
A successful export covers every reachable state through the chosen bound
using exact state equality. The exporter's state cap is a hard error.

A bad label means either of the example's two safety predicates failed.
Election Safety compares concurrent leaders' terms. State Machine Safety
compares delivered messages at matching indices. The reported leader and
commit flags show existential coverage only. This is the repository's
full actor example, not the production raft-rs library, and the bounded
graph does not establish eventual progress.

The fault mode promotes a candidate after a self-vote, before majority
confirmation. Two election timeouts can then create two leaders in the same
term. Native replay uses the same transition mutation and the original
safety predicates. These negative controls are deliberately injected faults.
