# Control in one place, data in another: does mixing engines pay?

One larger model: a Raft leader replicating to F = 1 to 4 followers, each tracked by the real raft-rs `Progress` methods,
with 64-bit indexes. The same properties are checked by explicit search, by Z3 on the whole cluster, and by two
ways of giving control to explicit search and indexes to Z3.

    . /path/to/venv/bin/activate      # packages of ../../extraction/requirements.txt
    python run.py --quick             # smaller tests, one repetition, writes results-quick.csv
    python run.py                     # tests, results.csv, and the results block below
    python run.py --tests | --bench | --table

## Short answer

* **Plain induction already solves this model.** One monolithic Z3 query proves every property for all indexes and any
  number of events, for each F. Neither mix proves more. End to end, monolithic was fastest up to F = 3, and close to a tie with
  mixed B at F = 4. *Recheck: first table, "monolithic induction + invariant" against both mixed rows.*
* **The encoding mattered more than the partition.** Bit-blasting the same query takes seconds for one follower and gave
  no verdict in 30 s for two. Translated exactly to linear integer arithmetic it takes a fraction of a second.
  *Recheck: "the same bit-blasted" row.*
* **Splitting by control vector (mixed A) hurts.** It repeats the same index reasoning once per control vector, and the
  number of vectors grows with F (8, 36, 120, 330). *Recheck: queries and Z3 time in the second table.*
* **Splitting by follower (mixed B) helps explicit search clearly, and Z3 only at the largest F.** The follower contract does not depend on F, so its Z3 time stays flat
  while the monolithic query grows. By F = 4 it needed less than half the Z3 time, but only tens to hundreds of milliseconds are at stake. The trend suggests a real gain for larger clusters, which we did not test. *Recheck: second table.* With
  native enumeration instead of Z3, the same decomposition reaches index bounds at which BFS of the whole cluster runs out of time or states,
  although BFS is faster at tiny bounds. So this gain comes from composition, not from mixing engines. *Recheck: explicit table,
  largest bounds.*
* **Shallow bugs are found fastest by BFS** with indexes up to 3. *Recheck: mutant table.*

This is one model with one kind of bug depth. It does not show that mixing never helps.

## Model

[cluster.rs](cluster.rs) is one text, compiled natively and lowered to Z3 by [../extraction](../extraction). The events reach 15 of the 16 upstream
`Progress` methods (all but `reset`), over the `Inflights` stub checked there (capacity 2).

The **leader** has `last` (log end) and `committed`. The **follower** entry has a `Progress` and `have`, the highest index that the follower stores.
Initially the leader has just been elected: `last` is anything, each follower stores any prefix of it, nothing is known to be
committed, and every `Progress` is `new(last + 1, 2)`.

**Network.** There is no message buffer. Entries a follower has stored stay stored, so any acknowledgement ever sent carries an index
of at most `have`. Handlers may therefore run at any time with any such index, and a rejection with any index and hint. This covers loss, delay, duplication and reordering of any number of messages,
and more: it is an over-approximation. A proof carries over to every such network. A violation could need a message that no
real follower sent.

| Event | Follows in raft.rs | Values |
|---|---|---|
| append, then persist | `append_entry`, `on_persist_entries` | new `last`, at most 2^64-2 |
| arrival | follower side | `have` grows, up to `last` |
| ack x | `handle_append_response` | x <= `have`, frees 0 to 2 inflight slots |
| reject x, hint y | `handle_append_response`, `maybe_decr_to` | y < x <= `last` (y may exceed `have`: divergent tail) |
| send up to x | `maybe_send_append`, `prepare_send_entries` | `next_idx` <= x <= `last`, not paused |
| send snapshot x | `prepare_send_snapshot` | `next_idx` <= x <= `committed`, not paused, recently active |
| heartbeat response | `handle_heartbeat_response` | |
| snapshot status | `handle_snapshot_status` | success or failure, at any time |
| unreachable | `handle_unreachable` | |

**The commit rule is hand-written.** `Configuration::committed_index` needs collections and was rejected by the extractor. `Leader::maybe_commit`
sorts up to five indexes instead. A test compares it with the real function, compiled natively, for all matched
indexes up to 6 (4 in quick mode).

Deviations from raft.rs, all of them choices of ours:

* One term, no configuration change, no leader transfer, no snapshot request by a follower, no group commit.
  The check in `RaftLog::maybe_commit` that the entry belongs to the current term is dropped, so the model may commit earlier.
* The leader persists at once, and its own `Progress` is replaced by `last`.
* `free_to` is replaced by freeing any number of slots, which includes the right number.
* The follower's commit index is always reported as 0. The leader only stores it.
* Handlers do not send. Sending is a separate event, so more interleavings exist. Empty appends change nothing and are left out.
* A snapshot can be sent whenever `next_idx` is committed, as if the log were compacted at any time.
* Arrival is not tied to an earlier send event, only to `last`.

**Properties**, in every reachable state:

1. A majority, counted directly, has matched `committed`. The leader counts with `last`.
2. `committed` never decreases, and no `matched` decreases.
3. `matched < next_idx`, `matched <= last`, and `matched <= have`, so what the leader counts is really stored.
4. A pending snapshot, `paused` and inflight messages occur only in Snapshot, Probe and Replicate respectively.
5. Leader and followers that are not in Snapshot form a majority.
6. No panic: no overflow, no `Inflights::add` when full.

With F = 1 Snapshot is unreachable, because nothing is committed that the follower has not matched. BFS confirms it.

## Methods

| Method | Verdict |
|---|---|
| **Explicit BFS** ([main.rs](src/main.rs)) | Unbounded in length, for indexes up to N |
| **Monolithic Z3** ([smt.py](smt.py)): BMC, k-induction on the properties, induction with a written invariant | BMC: D events. Induction: unbounded. All indexes up to 2^64-2 |
| **Mixed A** ([smt.py](smt.py)): control vectors explicit, indexes symbolic | As for monolithic BMC and induction |
| **Mixed B** ([contract.py](contract.py), [compose.py](compose.py)): Z3 contract for one follower, explicit search of an abstract cluster | Unbounded, all indexes up to 2^64-2 |
| **Mixed B without Z3**: the same facts by native enumeration | Unbounded in length, for indexes up to N |

**BFS.** No depth in the state, sorted followers, 16-byte packed states stored in full, and a cache of each follower's
successors, so the native code runs once per (follower, `last`, `committed`). Property checks and violations are native.

**Monolithic Z3.** The invariant is `Peer::inv` for each follower plus the properties. It is proved with them, never
assumed. The properties alone are not k-inductive for k up to 3. [lia.py](lia.py) turns the lowered bit-vector terms into integer terms with
explicit wrap-around and explicit ranges. It rejects any operator it does not know.

**Mixed A.** Everything but `matched`, `next_idx`, `pending_snapshot` and `have` is explicit: 8 follower controls.
Followers are sorted. Z3 lists each follower control's successors until none is left. BMC keeps one set of indexes per control vector and depth, and one relation per control
edge. Induction asks one question per control vector, with the same invariant. We did not compute exact sets of indexes per
control vector as [../partition](../partition) does. That needs quantifier elimination over 2 + 4F words, and the invariant makes it unnecessary.

**Mixed B.** The class of a follower is (state, paused, inflight count, recently active, `matched >= committed`). Z3 proves, for one follower and all indexes:

* *init*: the initial follower satisfies `inv`.
* *step*: from `inv`, no event panics, `inv` holds afterwards and `matched` does not decrease.
* *stable*: `inv` survives any growth of `last` and `committed` with `committed <= last`.
* *edges*: the list of class changes by an event is complete (enumeration ends with "unsat").
* *commit lemma*, once per F: for any matched indexes up to `last`, `maybe_commit` leaves `committed` alone or raises it to an index
  that is at most `last` and matched by a majority.

*Why they compose.* Take any run and suppose all followers satisfy `inv` before an event. An event of one follower changes only that follower and
perhaps `committed`. By *step* the follower satisfies `inv` again. By the lemma `committed` only grows, up to `last`, so by *stable* everyone still
satisfies `inv`. An append only raises `last` and perhaps `committed`, so the same argument applies. By induction on the run,
`inv` always holds. This gives properties 2, 3, 4 and 6. No follower's proof assumes anything about another follower, so there is no circularity.
For properties 1 and 5, the abstract search starts from all initial classes and applies every listed edge. When `committed` may grow, it lets any followers drop from `matched >= committed` to below, as long as a majority
remains. By *edges* and the lemma it covers every real run, and both properties can be read off the classes.

*When something fails.* The abstract search can visit clusters that no run reaches. A bad abstract cluster is therefore reported as UNKNOWN.
If *step* fails, Z3 looks for a run of one follower of up to 5 events with a growing environment. If the lemma fails, its model gives matched indexes. Either is turned into events of the full cluster
and must violate a property natively. Otherwise the answer is UNKNOWN.

## Checks

[checks.py](checks.py) runs before every benchmark and stops it on a mismatch.

* Every event in every reachable state of small clusters (one in seven for F = 3) gives the same result natively and in the whole-cluster formula, as integers and as bit vectors.
  Every method in `cluster.rs` is also compared on random 64-bit values near boundaries, unreachable states and panics included.
* Our BFS visits as many states as plain Stateright on an uncached model without symmetry. The states of the symmetric search are exactly the
  sorted images of the full one.
* Two mutants: the upstream clamp in `maybe_decr_to`, and one voter too few in the commit rule. Every method finds both, for F = 1 to 4 (mixed A BMC up to 3).
  Every trace is replayed natively on the mutant and is harmless on the original. BFS, BMC and Stateright agree on the
  shortest length. No induction passes on a mutant.
* All three states (Snapshot from F = 2 on) and commits, also above 2^40, are reached. The Z3 witnesses replay natively. For F >= 3
  Snapshot needs four events, so **the depth-3 BMC rows say nothing about Snapshot there**.
* The class edges found by Z3 for 64 bits equal those from enumeration up to index 4. This is a check, not a proof that 4 is always enough.
* A weakened invariant gives UNKNOWN, and a spurious class edge produces a bad abstract cluster.

Trusted without proof: the lowering, `lia.py`, Z3, and the step function around `cluster.rs`, which is written once in Rust and
once in Python. The checks above test them on small scopes. The properties are ours, not upstream's.

## Limits

* Z3 rows include about 0.3 s of Python, parsing and formula construction, shown as "Z3 start-up". The second table gives Z3 time alone. BFS is a native binary.
* Both Z3 proofs need the hand-written `inv`. Mixed B also needs a good choice of classes, but no fact about majorities in the invariant.
  The enumerated contract needs no invariant, and proves nothing beyond its bound.
* Five voters is the largest cluster tried, and the monolithic query is still easy there.
* The integer translation suits this model, which only adds one, compares and selects. Code with masks or products would need bit vectors.
* A stronger mixed A, for example one that shares lemmas between control vectors, might do better.

## Results

<!-- results -->
Median wall ms of 3 runs, whole process, limit 60 s (results.csv).

| Z3 method | Verdict covers | F=1 | F=2 | F=3 | F=4 |
|---|---|---:|---:|---:|---:|
| Z3 start-up (BMC depth 0) | nothing | 289 | 323 | 346 | 344 |
| monolithic induction + invariant | unbounded, 64-bit | 316 | 400 | 487 | 707 |
| monolithic, the same bit-blasted | unbounded, 64-bit | 6209 | no verdict: time limit | not run | not run |
| monolithic k-induction, k<=3 | unbounded, 64-bit | not proved, 467 | not proved, 776 | not proved, 1207 | not proved, 1313 |
| mixed A: induction per control vector | unbounded, 64-bit | 930 | 2288 | 9333 | 35236 |
| mixed B: Z3 contract + explicit cluster | unbounded, 64-bit | 668 | 680 | 684 | 740 |
| monolithic BMC, depth 3 | 3 events, 64-bit | 631 | 938 | 1833 | 2784 |
| mixed A: BMC over control, depth 3 | 3 events, 64-bit | 2079 | 6587 | 11766 | not run |

Z3 time alone, in ms, with the number of queries:

| Z3 method | F=1 | F=2 | F=3 | F=4 |
|---|---:|---:|---:|---:|
| monolithic induction + invariant | 28 (3) | 105 (3) | 166 (3) | 315 (3) |
| monolithic, the same bit-blasted | 6916 (3) | 30061 (3) |  |  |
| monolithic k-induction, k<=3 | 161 (12) | 564 (12) | 656 (12) | 593 (12) |
| mixed A: induction per control vector | 116 (48) | 1923 (76) | 8027 (160) | 31365 (370) |
| mixed B: Z3 contract + explicit cluster | 153 (99) | 152 (99) | 99 (99) | 101 (99) |
| monolithic BMC, depth 3 | 274 (4) | 924 (4) | 1463 (4) | 2111 (4) |
| mixed A: BMC over control, depth 3 | 1441 (42) | 7260 (42) | 11150 (42) |  |

Explicit methods. Verdicts are unbounded in length, for indexes up to the bound only.

| Followers | Indexes up to | BFS ms | BFS states | Contract + cluster ms | Abstract cluster states |
|---:|---:|---:|---:|---:|---:|
| 1 | 4 | 4 | 321 | 149 | 7 |
| 1 | 8 | 17 | 2599 | 323 | 7 |
| 1 | 12 |  |  | 2057 | 7 |
| 1 | 16 | 363 | 27371 |  |  |
| 1 | 32 | 15620 | 344147 |  |  |
| 2 | 2 | 3 | 895 |  |  |
| 2 | 4 | 20 | 21023 | 128 | 84 |
| 2 | 8 | 2389 | 925406 | 306 | 84 |
| 2 | 12 | no verdict: time limit |  | 1907 | 84 |
| 3 | 2 | 8 | 8709 |  |  |
| 3 | 3 | 90 | 108920 |  |  |
| 3 | 4 | 1568 | 813139 | 141 | 308 |
| 3 | 5 | 17379 | 4284528 |  |  |
| 3 | 8 |  |  | 315 | 308 |
| 3 | 12 |  |  | 1931 | 308 |
| 4 | 1 | 3 | 1523 |  |  |
| 4 | 2 | 71 | 82944 |  |  |
| 4 | 3 | 7692 | 2418888 |  |  |
| 4 | 4 | no verdict: more than 10M states |  | 201 | 1890 |
| 4 | 8 |  |  | 371 | 1890 |
| 4 | 12 |  |  | 2203 | 1890 |

Time to a natively replayed counterexample, ms:

| Method | F=1 follower mutant | F=1 commit mutant | F=3 follower mutant | F=3 commit mutant |
|---|---:|---:|---:|---:|
| monolithic BMC, depth 3 | 481 | 301 | 1181 | 347 |
| mixed A: BMC over control, depth 3 | 2267 | 964 | 7395 | 858 |
| mixed B: Z3 contract + explicit cluster | 481 | 705 | 460 | 679 |
| explicit BFS, indexes<=3 | 3 | 3 | 3 | 3 |
| explicit contract + explicit cluster, indexes<=4 | 123 | 133 | 105 | 119 |

Largest CPU use by other processes during one run: 0.7 s.
<!-- end results -->
