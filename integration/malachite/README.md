# Malachite's consensus driver under Stateright-TL: four validators, one Byzantine

**Status, 13 December 2026: partial.** 17 of 33 planned configurations have run. The run was
stopped when the host ran low on memory. Safety controls with two faulty validators, the
invalid-value scope and all five source mutants have **not** produced final results. See
[What has not run](#what-has-not-run). The 17 have also run under upstream Stateright and
under upstream with its open pull requests merged. See [Baselines](#baselines).

Three honest validators are unmodified `malachitebft_core_driver::Driver` instances from
[circlefin/malachite at 0a7347f3](https://github.com/circlefin/malachite/tree/0a7347f3a73202336459626563dfef1bdf9546d1)
(v0.9.0 plus later commits). Each contains Malachite's vote keeper, proposal keeper and round
state machine. The fourth validator is an adversary. `temporal::Graph` explores the model and
checks safety, and termination under fairness and synchrony assumptions.

[Adapter](model.rs) · [Context](context.rs) · [Checks](check.rs) · [Acceptance tests](tests.rs) ·
[Matrix](experiments.py) · [Raw results](sample/results.csv) · [Traces and replays](sample/traces/) ·
[Baseline driver](baseline.rs) · [Baseline results](sample/baseline.csv) ·
[Comparison](sample/comparison.txt) · [Merge audit](sample/audit.txt)

## Main result

Validator v0 is Byzantine and proposes in rounds 0 and 4. Rounds 0 to 5 are explored. The
adversary may deliver four messages of its choice. Timers are synchronous. Honest steps are
weakly fair and the adversary is never obliged to act.

| Consensus-layer relay modeled | States | F some decided | Latest first decision |
|---|---:|---|---|
| Polka and round certificates | 986,231 | Verified | round 5 (by round 4 is violated) |
| Polka certificates only | 653,672 | Verified | round 5 |
| Round certificates only | 1,033,601 | **Violated** | none within the bound |
| Neither | 694,774 | **Violated** | none within the bound |

The driver alone does not guarantee termination here. It needs the polka certificate that
`core-consensus` publishes with a re-proposal. Without it the adversary shows one validator a
prevote the others never see. That validator locks a value the others cannot accept, and no
later round gathers a quorum. With the relay, the adversary can still build two such hidden
locks on different values and waste rounds 1 to 4. Round 5 is led by the validator with the
newer lock, whose certificate releases the older one.

A violation means that some fair run exhausts rounds 0 to 5 without a decision. The bounded
model cannot tell a long delay from a permanent stall.

Agreement, valid decisions, no driver error or panic, no honest equivocation and monotone
lock, valid round, round and decision were verified in all 17 configurations.

## Model

* **Honest validators.** `Driver::process` is called on real inputs. `Run` in
  [model.rs](model.rs) mirrors the part of `core-consensus` between network and driver: it feeds
  back `NewRound`, applies a validator's own proposal and vote, supplies the proposed value,
  tracks timers, drops votes already held and ignores a polka certificate already known.
* **State identity.** `Driver` is neither `Clone` nor `Hash`. A state keeps each validator's
  input history to rebuild its driver, and a snapshot read through public accessors for
  equality. `Snap` documents what the snapshot omits and why.
* **Adversary.** A fixed alphabet of proposals (only in rounds the faulty validator leads),
  prevotes and precommits, each deliverable to each honest validator separately. Optionally
  genuine polka certificates. A budget bounds the number of adversary deliveries.
* **Fixed values.** Validator a proposes value 1 + a mod 2. One height. Proposer of round r is
  validator r mod 4, as in Malachite's test context.
* **Schedulers.** `unordered` delivers any honest message in flight next. `batch` lets a
  validator take its whole inbox at once, in a fixed order. `turn` also makes honest validators
  step in address order and delivers adversary messages at the recipient's turn. Each admits a
  subset of the executions of the one before.
* **Synchrony.** A timer is timely when no honest message is in flight and it is the oldest
  pending timer. An early-timer budget bounds other firings. `G timely` states the same
  condition as a formula over actions.
* **Termination** is `F some decided`. A decided validator halts in the model and Malachite's
  value sync is not modeled, so `F all decided` can fail for that reason alone.

## Completed configurations

Bit i of `faulty` is validator i. All use two values. "Sync" is the property
`G timely => F some decided`.

| Name | Scope | States | Transitions | Peak MiB | F some decided | Sync | Sync, decided by |
|---|---|---:|---:|---:|---|---|---|
| L-budget-0 | v0, rounds 0-5, 0 messages | 23 | 22 | 5 | Verified | Verified | round 1 |
| L-budget-1 | 1 message | 737 | 847 | 7 | Verified | Verified | round 1 |
| L-budget-2 | 2 messages | 12,161 | 15,653 | 28 | Verified | Verified | round 1 |
| L-budget-3 | 3 messages | 129,753 | 182,375 | 233 | Verified | Verified | round 2 |
| L-relay-both | 4 messages | 986,231 | 1,490,496 | 1,717 | Verified | Verified | round 5 |
| L-early-v0 | v0, 3 messages, 1 early timer | 1,560,486 | 1,990,147 | 2,890 | Violated | Verified | round 2 |
| L-early-v1 | v1 | 1,732,712 | 2,288,128 | 3,199 | Verified | Verified | round 0 |
| L-early-v2 | v2 | 688,528 | 818,310 | 1,460 | Violated | Verified | round 0 |
| L-early-v3 | v3 | 189,536 | 240,440 | 379 | Violated | Verified | round 0 |
| L-any-timer-order | v0, 3 messages, timers unordered | 284,879 | 355,295 | 546 | Violated | Violated | none |
| L-nil-any-round | v0, 2 messages, nil votes, any round | 254,977 | 408,383 | 434 | Verified | Verified | round 1 |
| L-adversary-certificates | v0, 3 messages, adversary certificates | 152,141 | 217,541 | 273 | Verified | Verified | round 2 |
| S-unordered | v3, round 0, unordered, asynchronous, 1 message | 296,336 | 1,639,973 | 589 | Violated | Verified | round 0 |
| S-batch | v3, rounds 0-1, batch, 1 early timer, 2 messages | 695,750 | 1,930,169 | 1,298 | Violated | Verified | round 0 |

Reading the table:

* One early timer plus three adversary messages can delay the decision past round 5, for three
  of the four Byzantine positions. The run for v3 was read. An early propose timeout in round 0
  splits the prevotes, then one hidden lock per later round blocks each proposer. On runs
  without early timers the same graphs verify a decision by round 0 or 2.
* With timers unordered, termination fails even on an idle network. The synchrony assumption
  must order timer expiry across validators.
* A five-message budget, and nil votes in any round with three messages, exceeded five million
  states and were not checked.

## Evidence

* The acceptance tests pass, 4 of 4. They cover an all-honest synchronous run, a disagreement
  under a one-third quorum, agreement of successors for states merged by snapshot, and silence
  of a real driver after it decides.
* 161 temporal verdicts were recomputed by a search that shares no code with the checker's
  tableau, product or fairness logic. All 161 agree.
* All 79 counterexamples replay on the model graph (`Graph::replay`). `check replay` then
  re-executes each on fresh drivers without a graph or checker and confirms the end condition.
* `check audit` visits a whole configuration and compares the enabled actions and successors
  of every pair of input histories merged into one state. All 17 configurations pass with no
  mismatch. [Counts](sample/audit.txt). See [A model flaw the baselines exposed, now fixed](#a-model-flaw-the-baselines-exposed-now-fixed).
* No reachable state raised a driver error, a panic or a Malachite debug assertion.
* Stateright-TL's own suite passed on this host before the experiment: 138 tests.

## Baselines

The same model, unchanged, was checked by Stateright's own checker in two builds, each
breadth first and depth first, on the 17 configurations above.

* **Stateright 0.31.0**, [ab8c8be](https://github.com/stateright/stateright/tree/ab8c8be9341505e0f71edbe5dd88ed275bd976a4).
* **0.31.0 with the open pull requests merged.** Eleven were open on 13 December 2026.
  [prs.py](prs.py) merges ten at pinned heads and checks the result against a pinned tree
  hash. #94 heads a stack containing #88, #89, #90, #91 and #93. #86 and #54 merge cleanly.
  #92 and #75 conflict with that stack, and the resolutions in `prs.py` are this experiment's
  edits, not the authors'. The merged tree passes its 109 library tests. **#45 is left out.**
  It is a 2023 draft that rewrites the depth-first checker to count state degrees and
  conflicts with 0.31.0 in 32 places. It changes no property semantics.

[baseline.rs](baseline.rs) attempts each Stateright-TL check in up to three ways.

| How | Meaning |
|---|---|
| direct | The property as the checker's API states it: `always`, `sometimes`, `eventually`, and `always_reachable` in the merged build. |
| history | `G timely => F p` as `eventually(an early timer fired or p)`. It reads a counter that the model state carries only when an early-timer budget is set. |
| encoded | Stateright-TL's question under weak fairness of honest steps, restated by hand as the invariant "goal reached, or some honest step is enabled". This equals the temporal property only because the graph is acyclic and the goals are stable. The checker does not check that argument. |

### Verdicts

Every state count equals Stateright-TL's, in both builds and both search orders. Wherever a
baseline could state a property, its verdict equals Stateright-TL's. No verdict differs.

| How stated | Checks per build and search order | Same verdict as Stateright-TL |
|---|---:|---:|
| direct | 119 | 119 |
| history | 124 | 124 |
| encoded | 158 | 158 |

All 572 paths the baselines reported were re-executed on the model and confirmed.

What the baselines could not state directly:

* **The step invariant** (lock, valid value, round and decision never regress) in all 17
  configurations. Their properties read one state.
* **`G timely => F p`** in all 17. It is a condition on actions. In 16 configurations the
  model happens to count early timers in its state, so the `history` form works. In
  `S-unordered` no such counter exists and the property cannot be stated without changing the
  model.
* **Weak fairness of honest steps while the adversary may stay idle.** `eventually` ranges
  over maximal paths, so the adversary must act while it can. The pull requests' fairness
  classes constrain cycles and are predicates on an action alone. This graph has no cycle, and
  whether a delivery is the adversary's depends on the state. On this model the two readings
  gave the same verdicts: a path on which the adversary spends its remaining messages
  harmlessly reaches the same stuck state.

What the merged build states and Stateright-TL does not: `always_reachable`, CTL's AG EF. "A
decision stays reachable from every reachable state" holds in 9 configurations and fails in 8,
including both without polka-certificate relay. There the checker returns a five-step path to
a state from which no decision can follow. LTL cannot express this property.

Upstream 0.31.0 can miss an `eventually` counterexample when a state is revisited (its own
test `fixme_can_miss_counterexample_when_revisiting_a_state`). It did not here, because every
goal is stable: once true on a path it stays true.

### Cost

Wall-clock seconds for exploration plus all checks, and peak resident memory in MiB. Single
runs with twelve threads. Stateright-TL keeps the whole graph. The 0.31.0 checker keeps
fingerprints. The merged build explores once more, on one thread, for each `eventually` or
`always_reachable` property, 3 to 11 times per configuration here.

| Name | States | Stateright-TL | 0.31.0 BFS | 0.31.0 DFS | Merged PRs BFS | Merged PRs DFS |
|---|---:|---:|---:|---:|---:|---:|
| L-relay-both | 986,231 | 69.7 s, 1,717 | 5.3 s, 117 | 6.7 s, 26 | 120.5 s, 420 | 116.9 s, 401 |
| L-relay-none | 694,774 | 45.6 s, 1,188 | 3.5 s, 71 | 3.0 s, 18 | 51.9 s, 153 | 49.3 s, 141 |
| L-budget-3 | 129,753 | 7.8 s, 233 | 0.4 s, 22 | 0.9 s, 9 | 16.3 s, 61 | 16.1 s, 57 |
| L-early-v1 | 1,732,712 | 42.6 s, 3,199 | 5.6 s, 188 | 9.3 s, 27 | 63.9 s, 634 | 63.3 s, 609 |
| S-unordered | 296,336 | 13.0 s, 589 | 1.5 s, 62 | 2.4 s, 12 | 21.9 s, 164 | 21.3 s, 160 |
| S-batch | 695,750 | 16.7 s, 1,298 | 6.2 s, 116 | 7.5 s, 17 | 31.3 s, 197 | 30.7 s, 188 |

On the configurations above 100,000 states the 0.31.0 checker is 2 to 23 times faster than
Stateright-TL and uses 9 to 118 times less memory. [All 17 rows](sample/comparison.txt).
Stateright-TL's times include its independent oracle and trace export. The Stateright-TL runs
of 15 configurations date from 12 December and the baselines from 13 December, on the same host.

### A model flaw the baselines exposed, now fixed

This flaw is fixed. Every result in this directory comes from the fixed model or is unaffected
by the fix, as explained below. Under 0.31.0, depth-first search of `S-batch` reached 688,768 states and breadth-first
688,568. The cause was in this model, not in either checker and not in Malachite. A state's
identity is a snapshot of each driver, and the snapshot treated received votes as a set.
Malachite's skip-round certificate carries the first vote received from each validator for a
round ahead of the driver's own, and the model relays that certificate. Two histories that
differed only in whether the adversary's prevote or precommit arrived first were merged but
published different certificates. 468 of 592,080 merged pairs in `S-batch` had different
successors. The sampled acceptance test had not hit one.

The snapshot now records which of the two came first. `S-batch` grew to 695,750 states and
`L-nil-any-round` to 254,977. Both were re-run and every verdict is unchanged. The audit of
the fixed build finds no mismatch in any of the 17 configurations. The other 15
configurations kept their state counts, and the audit of the earlier build had found no
mismatch in any of them, so their 12 December results stand. Every counterexample was always a
real execution, because each state carries a real input history.

## What has not run

| Planned | Purpose | State |
|---|---|---|
| S-turn-early, S-invalid-value | Safety with early timers. A proposer offering an invalid value. | Not run in the final build |
| N-two-faulty-10, N-two-faulty-8 | Two faulty validators must break agreement | Not run in the final build. An earlier build found the disagreement with 10 messages (5.9M states) and none with 8. |
| N-quorum-third | A one-third quorum must break agreement | Covered by an acceptance test only |
| N-directed-original, 10 mutant runs | Five single-edit mutants of Malachite, each on a liveness scope and a directed safety scope | Not run |
| Baselines for the six unmutated rows above | Same comparison as for the 17 | Wait for those rows |
| Upstream pull request #45 | Part of "all open pull requests" | Left out of the merged build, see [Baselines](#baselines) |

Resume with `python integration/malachite/experiments.py ../malachite S-turn S-invalid N- M-`.
Rows already in `sample/results.csv` are kept. The largest remaining runs peak near 5.5 GiB.

Two of the mutants remove Tendermint's locking rules. By hand analysis a disagreement then
needs about eight adversary messages over four rounds, which is beyond the scopes that fit in
memory here. If they survive, agreement has been verified only in scopes where locking is not
needed for safety. That would be the main limitation of the safety results.

## Limits

* Every scope is bounded: rounds, adversary deliveries, early timers and scheduler. The
  unordered network was exhausted only for round 0 with one adversary message.
* Results concern the driver, vote keeper and state machine plus this re-implementation of the
  consensus glue. Signature checks, WAL, value sync, commit certificates, rebroadcast, streaming
  and the network are outside the model.
* Timely timers assume equal timeout durations. Ties at start are broken by address.
* An asynchronous application, more than two values, voting-power changes and several heights
  were not explored. The `app` and `invalid` keys exist but have no final results.
* The snapshot omits fields argued to be write-only. One such argument was wrong and is fixed.
  The audit compares every merged pair one step ahead. It is strong evidence, not a proof
  that merged states are bisimilar.
* Peak memory was about 1.1 KiB per state on this host. Times are single runs.

## Malachite's own specifications

From reading the repository at the pinned revision. The Quint model states one consensus safety
invariant, `AgreementInv`, and no temporal formula. Its configurations are scripted runs, with
no exhaustive search and no synchrony or fairness. Model-based tests replay traces against the
round state machine and the vote keeper, not against the driver. The hidden-lock scenario
appears there as one scripted run.

## Run it

Use Rust 1.88 or later and Python 3. Keep Malachite in a separate directory.

```sh
git clone https://github.com/circlefin/malachite.git ../malachite
git -C ../malachite checkout --detach 0a7347f3a73202336459626563dfef1bdf9546d1
python integration/malachite/run.py ../malachite            # acceptance tests
python integration/malachite/experiments.py ../malachite    # matrix, writes sample/
python integration/malachite/run.py ../malachite -- replay "integration/malachite/sample/traces/L-relay-none.F_some_decided.json"
python integration/malachite/run.py ../malachite -- audit faulty=1000 rounds=1 sched=batch early=1 adversary=2
```

The baselines need two Stateright checkouts.

```sh
git clone https://github.com/stateright/stateright.git ../stateright-upstream
python integration/malachite/prs.py ../stateright-upstream ../stateright-all-prs
python integration/malachite/baselines.py ../malachite ../stateright-upstream ../stateright-all-prs L- S-unordered S-batch
```

Results here are from Windows 11 on an Intel Core i7-1255U with 16 GB, Rust 1.100.1, twelve
exploration threads.
