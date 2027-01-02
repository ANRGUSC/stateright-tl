# Direct symbolic Raft schedule

The extractor reads [step.rs](step.rs) directly. No prior graph, trace table
or Rust execution is needed for solver input. This file is a **handwritten
projection** of the repository's three-server [Raft example](../../../../examples/raft.rs)
under the schedule below. Automatic Rust extraction applies to the scalar
projection, not the arbitrary actor implementation. The differential check
builds the original actor code independently, including its election and state
machine safety predicates.

Servers 0 and 1 compete in term 1. Both can seek the vote of server 2. Input
`2 * event + candidate` selects a single action, from a 16-value domain.

| Event | Native action | Phase after delivery |
|---|---|---|
| 0 | Election timeout, self vote | 1 |
| 1 | Deliver vote request to server 2 | 2 granted or 3 denied |
| 2 | Deliver vote response | 5 leader or 4 stalled |
| 3 | Deliver leader's startup broadcast | 6 local append |
| 4 | Deliver nonempty log request to server 2 | 7 replicated |
| 5 | Deliver acknowledgment to leader | 8 leader committed |
| 6 | Fire replication timeout on leader | 9 heartbeat pending |
| 7 | Deliver heartbeat with leader commit | 10 follower committed |

The first two state words track the two candidates' phases. Both start at
phase 0. The third stores the voter's choice plus one or zero for no choice.
The fourth records simultaneous leaders. The native oracle checks both
original safety predicates on every transition. No conflicting delivered
prefix is reachable in this schedule before the first split leadership.
A vote request carries an empty candidate log, so the common voter refuses
it after appending an entry. The negative control forgets the vote while
the voter's log is empty. The fault can first manifest after six events.

Only the listed actions, in order for each candidate, are scheduled.
The two lists may interleave arbitrarily. Inapplicable inputs and events
after the first violation stutter. All other messages are delayed. There
are no crashes, retries, later terms or competing append streams here.
This experiment does not establish safety for unrestricted Raft.

## Native validation

Run from this folder.

```sh
cargo test --release --locked -- --nocapture
cargo run --release --locked -- normal 0 2 4 6 8 10 12 14
cargo run --release --locked -- fault 0 1 2 3 4 5
```

The test recursively checks every productive interleaving from the native
initial state, also testing all disabled choices once at each prefix.
It compares Rust step outputs with observations of real actors, queued
messages and safety predicates. Every productive transition uses an enabled
action of the actual native model. Native replay accepts whitespace-separated
inputs and requires a violating endpoint in fault mode.
