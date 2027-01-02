# Epistemic pilot

From this directory run `cargo test --release`, `cargo run --release`,
`cargo run --release --example freshness` and
`cargo test --manifest-path bridge/Cargo.toml`. The last command needs the
parent SRTL checkout. No changes to the production checker are required.

## Reachability results

Each cell counts violating states, not executions. Safety checks G safe
over all states. Knowledge checks G(target implies knowledge of fact)
use current observations over the entire reachable set, including states
outside the target. No fairness or perfect recall. See [proofs](THEORY.md).

|Fragment|States|Targets|Safety|First agent|Everyone|Common|
|---|---:|---:|---:|---:|---:|---:|
|Handshake|8|2|0|0|0|2|
|Lost acknowledgement|4|2|0|2|2|2|
|Two-phase commit dissemination|16|1|0|0|0|1|
|Forget decision|16|1|0|1|1|1|
|Premature commit|16|2|3|2|2|2|
|Election announcement|8|2|0|0|0|2|
|Completion bit only|8|2|0|2|2|2|

The handshake asks whether delivery is known at the end of the exchange,
including a truncated exchange. Safety forbids spurious acknowledgements.
Commit asks whether both votes were yes when both audit entries record commit.
Safety requires validity and consistency. Election asks who won after both
deliveries. Safety requires every stored identity to be correct.

A first observer receiving only “done” cannot distinguish winner 1 from
winner 2. One extra bit suffices for this binary choice. In the bridge,
a tailored invariant requiring the correct identity at completion matches
knowing which winner was elected on every target state. The three extra
detections over basic safety reflect stronger specifications. This is
not a general advantage over LTL. Common knowledge already fails in all
controls because indistinguishability chains reach earlier states.

The standalone BFS checks the invariant fragment of LTL directly. The
bridge uses SRTL Model transitions and its native always checker on election.
The four mutations are curated examples, not a detection-rate estimate.
The exhaustive library test compares 4,096 four-state configurations
with explicit search. A witness is a refuting alternative for one agent,
not a complete common-knowledge chain.

## Freshness and cost

For values 0 through 10 moving at most one unit per tick, an observer sees
the last sample x and knows its age d. It can decide whether the current
value is at least 5 exactly when x-d >= 5 or x+d < 5. For ages 0 through 5,
coverage was 11/11, 25/31, 29/49, 24/65, 16/79 and 6/91. Each feasible
pair of sample and current value counts once. This is not a probability.

Local release build, median microseconds of seven evaluations, three
offset partitions of width four, only state zero false, one connected
component. Input construction excluded. Timings vary on shared CPUs.

|States|Everyone|Common|
|---:|---:|---:|
|10,000|466|9,403|
|100,000|17,765|39,889|
|1,000,000|180,052|1,203,632|

These are synthetic evaluation costs. End-to-end overhead, memory,
real protocol performance and general temporal nesting remain open.
