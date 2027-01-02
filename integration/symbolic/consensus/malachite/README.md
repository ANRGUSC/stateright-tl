# Bounded Malachite consensus graphs

Run from the repository root with Python 3.10+, curl, tar and Rust 1.90.

```sh
python3 integration/symbolic/consensus/malachite/exports.py /tmp/graphs
```

The script checks the archive digest for [circlefin/malachite at 0a7347f3](https://github.com/circlefin/malachite/tree/0a7347f3a73202336459626563dfef1bdf9546d1), builds two isolated driver trees under target/symbolic-malachite, and writes twelve JSON graphs. The clean driver is unmodified. The second build applies the existing never-locks mutation to the state machine, removing the lock update on a non-nil precommit. It leaves the property unchanged. The command fails on unexpected verdicts, native replay mismatches or a graph exceeding 100,000 states.

[The existing consensus model](../../../malachite/README.md) calls three actual Malachite Driver instances and models the fourth validator as Byzantine. We reuse its state equality, message universe and action scheduling. The turn scheduler batches honest deliveries and bounds adversary message deliveries. We set rounds=1 (rounds 0 and 1), early=0, nil=0 and anyround=0. Other options retain the model defaults. No networking, signatures, application process or disk run in this model.

For each reachable state we require agreement, valid decisions, absence of driver faults, no honest equivocation, and a lock for each honest validator whose last precommit is non-nil. The lock must have the same value in that round or come from a later round. The mutant violates the lock condition. These runs do not establish an agreement failure or a liveness result.

| File stem | States | Edges | Highest honest round | Mutant bad states | Shortest mutant violation in actions |
|---|---:|---:|---:|---:|---:|
| mal-v3-a0-d8 | 8 | 7 | 0 | 4 | 3 |
| mal-v3-a1-d8 | 76 | 102 | 0 | 48 | 3 |
| mal-v3-a2-d8 | 353 | 572 | 0 | 246 | 3 |
| mal-v0-a2-d10 | 1,941 | 2,592 | 0 | 0 | None through 10 |
| mal-v0-a3-d10 | 10,733 | 16,198 | 0 | 132 | 5 |
| mal-v0-a1-d24 | 687 | 789 | 1 | 128 | 18 |

Each stem gives the Byzantine validator, adversary budget and action depth. Append -fault for the mutated driver. Both builds had the same graph counts at these bounds. No clean case reached a bad state. A faulty proposer with two deliveries through depth ten did not expose the injected defect. The corresponding three-delivery case found it in five steps. The depth-24 runs exercise round progression, including a faulty proposer in round zero.

The graph exporter enumerates the reachable native states before solver invocation. It replays a shortest native violation using the model's enabled actions and checks each reached state. The downstream solver receives the graph and bad-state labels. Comparison must account for this initial exploration cost. A graph-only timing measures bounded reachability on precomputed data.
