# How far does source extraction reach?

[lowering.py](lowering.py) rewrites the earlier [extractor](../../extraction/lower.py) for a larger subset of
Rust and applies it to four upstream types, then unchanged to five more. The same method text is compiled
natively, compared with the Z3 terms, and checked by depth-free Stateright BFS and by Z3.

    . /path/to/venv/bin/activate            # z3-solver 4.15.4.0, tree-sitter, tree-sitter-rust
    python run.py --quick                   # smaller tests, one repetition, writes results-quick.csv
    python run.py                           # everything, writes coverage.csv and results.csv
    python run.py --tests | --bench | --table   # correctness only | benchmark only | reprint

## Using the lowering

    p = Program([source, ...], features=[...], ignored_macros=[...])   # Rust text, str or bytes
    c = Component(p, "Progress")            # one struct with a definition in those sources
    state, domain = c.fresh("s")            # {"matched": BitVec, "ins.count": ..., "paused": Bool}, enum ranges
    new, ret, guard = c.call("maybe_update", state, [index])

State is a flat dict of terms at the declared widths. Python integers are accepted too. `guard` is true exactly when a
build with overflow checks does not panic, and `new` and `ret` mean nothing where it is false. Assert `domain` for a
symbolic pre-state, and never assume `guard` unless you have checked it. Pass `None` for an ignored argument. Enums
are 8-bit positions in declaration order. Fields of unsupported type are removed from the struct
(`p.removed` says why) and any code naming one is rejected. Failure is `Unsupported`, with `.why` and `.line`.
`components.system(name)` gives the closed systems used here, with `init`, `step(kind, x, y)`, `safe` and `inv`.

## Supported Rust

`if`/`else`, `match` (enums without payload, integers, inclusive ranges, `|`, guards, bindings), `return` anywhere,
`let` with shadowing, deferred initialization and `let ... else`, `if let Some(..)`, plain and compound assignment,
struct literals with a base, nested structs, constants, type aliases, `Self`, method and associated calls, `*self = ...`.
All integer types with `+ - * / % << >> & | ^ !`, comparisons, casts, `min max clamp abs_diff div_ceil unsigned_abs`,
`saturating_` (unsigned), `wrapping_`, and `checked_` or `try_from` followed by `unwrap`, `expect`, `unwrap_or` or a pattern.
`panic!` is a false guard. Named logging macros are skipped if their arguments are plain field reads.

Rejected: loops, closures, `Option` or tuple fields, `Vec` and indexing, floats, generics, `&mut` other than a receiver,
let chains, recursion, `assert!`, unsuffixed literals whose type needs inference across statements. The lowering relies
on rustc having accepted the source, and on 64-bit `usize`.

## What was checked

* [test.py](test.py) compares every output of every extracted method, held-out types included, on random full-width
  inputs biased to boundaries. A native panic must coincide with a false guard.
* 44 functions in [tests/synthetic.rs](tests/synthetic.rs) target returns in nested branches, evaluation order, short circuits and
  widths. Three are run on every pair of 8-bit inputs and five more on a grid (all on a coarser grid in quick mode).
* For each closed system every event is compared in every state reachable with a few inputs. That enumeration also
  confirms the state count of Stateright at each depth.
* `target_max_depth(D+1)` generates the states D events away but never evaluates properties on them. Bounded runs therefore
  evaluate each successor as it is generated. Each mutant must pass one event below its shortest failure and fail at it.
* 25 unsupported constructs must be rejected with their name and line. Five deliberately broken lowerings must be caught.
* One mutated upstream line per system must fail in BFS and in Z3 at the same length, and the Z3 trace is replayed natively.

## Adapters and stubs

[harness/](harness) holds one Rust file per system, compiled natively and lowered from the same text. So a wrong property would be
wrong in both engines. It is not evidence about the full crates.

* `raft`: `Progress` driven by nine events that follow the call sites in `raft.rs`. `Inflights` is a stub with only `count` and
  `cap`. It matches the real one on all sequences of up to 8 `add`, `free_first_one` and `reset` calls. `free_to` and `set_cap` are not modelled.
  The capacity is 2.
* `reno`: `Reno` after a handshake with MSS 1480, with ACK, duplicate ACK, loss, timeout and window events in KiB.
  `Instant` and the unused `&RttEstimator` are `()`.
* `rtt`: `RttEstimator` without its `Option` fields `timestamp` and `max_seq_sent`, so samples are supplied directly.
  The initial state is copied by hand because `default` is rejected. `tcp_trace!` expands to nothing.
* `threshold`: Malachite `ThresholdParam`, a pure function. There is nothing for BFS to explore.

Upstream item text is unchanged apart from dropped attributes and struct fields. Trait methods become inherent ones.

## Properties

* `raft`: `matched < next_idx`; `matched` and `committed_index` never decrease within a term; `pending_snapshot` is zero outside
  Snapshot, `paused` only holds in Probe, inflights only in Replicate; an accepted append advances exactly when it is new; no panic.
* `reno`: `cwnd >= mss` and `ssthresh >= 2 * mss`; the effects documented for zero-length ACKs, repeated loss and repeated timeouts;
  outside recovery an ACK adds at most one MSS and respects the receive window; no panic.
* `rtt`: `min_rto <= rto <= 60 s`; backoff never shortens the RTO; `rto_count < 3`; no panic.
* `threshold`: `min_expected` is the least weight that `is_met` accepts, for both built-in thresholds and every `u64` total.

Verdicts: "BFS fixpoint" is unbounded in length, for inputs below N. "BFS depth" and "Z3 BMC" cover up to four events. "k-induction"
tries the property alone for k up to 3. "1-induction + invariant" adds the hand-written `inv`, which is proved along with it and never assumed.
It is unbounded in length, for all inputs below N, and "all" is taken as far as it goes: every index but `u64::MAX` for raft,
flight sizes below 2^64 bytes for Reno.

## Behaviour at the edges of the adapters

No property failed under the adapters' input ranges. Outside them, on unmodified code (`test.py` prints and checks each trace):

* `RttEstimator::sample` overflows `u32` for extreme samples: for example one sample of 1,431,658,563 ms (16.6 days; Z3 may print another), or two of 2^29 ms (6.2 days).
  Below 2^29 ms no sequence panics, by induction. The caller passes elapsed time since a segment was sent. A release build would wrap instead.
* `Progress::optimistic_update(1)` after `maybe_update(3)` gives `next_idx < matched`. `raft.rs` only sends entries from `next_idx` on.
* `Reno` leaves recovery with `cwnd` above the receive window if a loss is reported with more than twice that window in flight.
  This check is excluded from the property, because in-flight data is normally limited by the window.

## Results

Per-method coverage with the first blocking construct and its line is in [coverage.csv](coverage.csv).

Coverage is 31 of 36 methods of the four target types: all of `Progress` (16, over the `Inflights` stub), `Reno` (8) and
`ThresholdParam` (3), and 4 of 9 in `RttEstimator`. The five other types give 33 of 77: `Duration` 20/23, `Instant` 9/20,
`Cubic` 3/12, `Inflights` 1/11 and the quorum `Configuration` 0/11. Those types were not used to choose features, although `rtt`
calls two `Duration` methods. Four bugs were fixed after that run, none adding syntax: a crash while reporting an error,
`call` returning the modified copy as the new state for a `mut self` receiver, a by-value receiver copied after the arguments
ran instead of before, and an upper-case pattern binding read as a comparison. The subset fits scalar state
machines and small value types. Collections, `Option` state and floats stop it immediately.

### Timings

`python run.py` or `python run.py --bench` replaces the table between the markers.

<!-- timings -->
Median wall ms (results.csv). BFS depth and Z3 BMC depth are bounded to 4 events.

| Component-inputs | BFS fixpoint | BFS depth | Z3 BMC depth | k-induction | 1-induction + invariant |
|---|---:|---:|---:|---:|---:|
| raft-4 | 5 (states=575) | 5 (states=466) | 450 | 1922 (not proved) | 206 |
| raft-8 | 110 (states=13849) | 28 (states=8280) | 542 | 1684 (not proved) | 209 |
| raft-12 | 1601 (states=96275) | 196 (states=43790) | 614 | 1752 (not proved) | 215 |
| raft-16 | 11255 (states=389293) | 846 (states=141684) | 655 | 1698 (not proved) | 210 |
| raft-18446744073709551615 |  |  | 8254 |  | 1517 |
| raft-mutant-16 | 4 |  | 186 |  |  |
| reno-4 | 7 (states=4427) | 3 (states=31) | 3375 | 7514 (not proved) | 2657 |
| reno-16 | 229 (states=65937) | 4 (states=230) | 5131 | 10441 (not proved) | 1890 |
| reno-64 | 9866 (states=734173) | 12 (states=1190) | 6200 | 5428 (not proved) | 2059 |
| reno-18014398509481984 |  |  | 19996 |  | 2087 |
| reno-mutant-64 | 5 |  | 670 |  |  |
| rtt-8 | 3 (states=300) | 3 (states=87) | 12661 | 3828 (not proved) | 1352 |
| rtt-64 | 59 (states=18732) | 12 (states=3706) | 6824 | 1463 (not proved) | 1174 |
| rtt-128 | 464 (states=74829) | 52 (states=14357) | 9695 | 3111 (not proved) | 1086 |
| rtt-536870912 |  |  | 23511 |  | 2720 |
| rtt-mutant-128 | 54 |  | 1173 |  |  |

Other: raft-4 Z3 depth 0 149 ms, reno-4 Z3 depth 0 115 ms, rtt-8 Z3 depth 0 174 ms, threshold-quorum validity, all u64 2004 ms, threshold-honest validity, all u64 2545 ms

Largest CPU use by other processes during one run: 0.3 s
<!-- end timings -->

`[2/3]` means that one of three runs gave no answer in time, and the median covers the others. `FAILED` marks a wrong verdict or a crash. Every Z3 row includes starting
Python, parsing and lowering ("Z3 depth 0"). An empty BFS cell was not run, because its first step alone has too many events.

What the table shows:

* **Bounded:** BFS is far ahead of Z3 on Reno and RTT, where division makes Z3 slow and few states are reachable. Z3 passes BFS
  only on raft at 16 inputs, where some events have 256 variants.
* **Unbounded:** BFS is faster for small inputs and its cost grows steeply with them. The induction time hardly moves. Induction
  overtakes BFS on raft between 8 and 12 inputs and on Reno between 16 and 64, and does not on RTT up to 128.
* **Bugs:** BFS finds each mutant before Z3 does, since all three are shallow.

Independent of timing: the property alone is not inductive for any k up to 3 at the listed sizes, so the unbounded Z3 proofs need the hand-written
invariant. With it, one query covers the full input ranges, which enumeration cannot.
