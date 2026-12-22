# Native Rust method extraction for bounded safety

The [adaptive driver](../README.md) can now race native Stateright BFS against
incremental Z3 for two independently developed Rust protocol components.
The symbolic transitions come from parsing the pinned method bodies. The
adapter supplies entry points, state projection, initial values, inputs,
event dispatch and safety checks. Scope is deliberately limited to these
source revisions on 64-bit Linux.

## Reproduce

From the Stateright-TL repository root with Git, stable Rust and Python 3.10+:

```sh
python3 -m pip install -r integration/adaptive-smt/extraction/requirements.txt
python3 integration/adaptive-smt/extraction/run.py raft 2048 6
python3 integration/adaptive-smt/extraction/run.py reno 2048 6
python3 integration/adaptive-smt/extraction/verify.py
python3 integration/adaptive-smt/benchmarks/extracted.py
```

The first build fetches both Git revisions into target/adaptive/upstream,
checks file digests and generates a Rust include file there. The benchmark
writes target/adaptive/extraction.csv. Add --mode smt or --mode bfs to
run.py to force a backend. A local negative control can be run with
`run.py reno 12 3 --mode smt --mutant`. Exit codes are 0 for bounded safety,
1 for a violation and 2 for inconclusive checks or invalid arguments.
The size argument is the number of possible inputs per step (1..4096).
Depth is the maximum number of deliveries (1..16).

## What is extracted

* [TiKV raft-rs Progress](https://github.com/tikv/raft-rs/blob/b7a2521ac2fb5a68fab382eb62145f29ae1f4163/src/tracker/progress.rs).
  The extractor starts at maybe_update and follows its call to resume.
  Start matched at 3 and next_idx at 5 as in test_progress_update, with
  paused true. Action a acknowledges index a. Check both running maxima,
  the returned advance flag and pause behavior. The mutant forces paused
  true after advancement.
* [smoltcp TCP Reno](https://github.com/smoltcp-rs/smoltcp/blob/9061cfcd2806fba9c4e8352140ebc61fbe14ae24/src/socket/tcp/congestion/reno.rs).
  Extract on_loss and on_rto. Even actions signal loss, odd actions timeout,
  with flight size floor(a/2) times 1024 bytes. Use the source constructor's
  default field values, MSS 1024 and window limit 65536. Check window and
  threshold lower bounds, entry into recovery, no further change on duplicate
  loss during fast recovery, collapse to one MSS on timeout and preservation
  of ssthresh on subsequent timeouts within RTO recovery. The mutant clears
  ssthresh on a repeated timeout. ACK processing is outside this slice.

The harness permits any sequence from these alphabets, including inputs a
full stack might suppress. No claim about whole-stack reachability follows.
The native build compiles exact method text in local impl blocks over reduced
structs. Reno's unused Instant argument is represented by (). The benchmark
does not link the full upstream crates. Native and symbolic properties are
separate handwritten checks. Source files and generated copies stay in target.

[lower.py](lower.py) uses tree-sitter-rust to resolve the selected impl
methods and concrete self calls. It walks statements in order, carries local
bindings, merges guarded assignments with ite, and lowers the unsigned
operations used here to 64-bit bit-vectors. Plain addition, multiplication
and shifts emit definedness obligations. A possible undefined operation
yields UNKNOWN. A collision with an unsupported file digest stops the build.
The pinned input gate matters because this walker has no general Rust type
checker, borrow semantics, macro expansion or trait dispatch. Extending it to
new methods requires auditing the subset and repeating the differential tests.

The solver checks each prefix for violations or failed arithmetic guards
before retaining any proved fact. The same 25 ms delayed race as the parent
integration runs both paths when necessary. The solver limit is 8 seconds
per query and the outer case budget is 30 seconds. Both engines must replay
any reported witness natively. The first successful worker can finish the
check without waiting for the other. Bounded safety relies on the source
projection, lowering and adapters, plus the backend's normal assumptions.

## Checks

[verify.py](verify.py) compares native outputs against the grounded Z3 terms
for every prefix, including the initial state. Each path fixes all inputs,
checks domain and arithmetic guards, then compares every state field and
the violation flag. Raft's return value is checked by the postcondition.
There are 4,681 prefixes at size 8 and depth 4 for Raft, and 1,885 at size
12 and depth 3 for Reno. Both original and mutant cases are included, for
13,132 comparisons. The runner also checks the four upstream Raft example
inputs and the first two timeouts from repeated_rto_holds_ssthresh, digest
rejection, the u64 addition boundary and budget exhaustion. The original
upstream suites are not invoked. Larger benchmarks compare verdicts only.

## Timings

[Raw measurements](../benchmarks/extracted.csv) from Linux x86-64, AMD EPYC 9V74,
Rust 1.100.1, Python 3.12.16 and Z3 4.15.4. All 90 runs used depth six.
Wall times in milliseconds are medians of three rotated runs per mode,
including worker startup, per-worker parsing and solver setup, scheduling
and cancellation. Common source fetch, native build and parent startup are
excluded. CPU sums child user and system time, including the losing worker.
The collected run used modulo two for event parity, subsequently written
as a low-bit test for Clippy. The two expressions agree for every u32.

| Component | Inputs | BFS states | BFS ms | SMT ms | Auto ms | Auto CPU ms | BFS / auto |
|---|---:|---:|---:|---:|---:|---:|---:|
| raft | 8 | 31 | 1.50 | 128.20 | 2.34 | 1.53 | 0.64x |
| raft | 256 | 1519 | 19.40 | 138.54 | 20.83 | 17.31 | 0.93x |
| raft | 512 | 3055 | 82.22 | 104.25 | 86.84 | 142.76 | 0.95x |
| raft | 1024 | 6127 | 316.51 | 121.13 | 159.01 | 287.77 | 1.99x |
| raft | 2048 | 12271 | 1239.67 | 199.24 | 150.18 | 268.43 | 8.25x |
| reno | 8 | 18 | 2.06 | 185.58 | 2.18 | 1.67 | 0.95x |
| reno | 256 | 2109 | 33.38 | 286.86 | 31.47 | 35.70 | 1.06x |
| reno | 512 | 4285 | 121.18 | 219.92 | 126.39 | 214.66 | 0.96x |
| reno | 1024 | 8637 | 490.66 | 242.59 | 267.17 | 506.99 | 1.84x |
| reno | 2048 | 17341 | 2130.77 | 282.53 | 271.05 | 506.25 | 7.86x |

Both cases crossed between 512 and 1,024 inputs per step. At 1,024
inputs Raft has 6,127 states, yet BFS still evaluates 5,228,544 transitions.
The large branching factor matters. With 512 indices the competing worker
nearly doubled Raft's aggregate CPU time for little change in wall time.
The race adds overhead and timings vary across repetitions. In particular,
auto beating standalone SMT in some rows reflects noisy independent trials.
These selected two-component results cannot establish a universal threshold.
