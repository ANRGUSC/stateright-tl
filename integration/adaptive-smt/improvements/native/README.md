# Z3 inside the Rust process

How much of the old SMT path is fixed overhead, and how far does the crossover
against BFS move once Z3 runs in process, with no Python and no SMT-LIB text?

```sh
. <venv with extraction/requirements.txt>/bin/activate
python3 integration/adaptive-smt/improvements/native/run.py          # all checks and benchmarks
python3 integration/adaptive-smt/improvements/native/run.py --quick  # checks plus a few cells
python3 integration/adaptive-smt/improvements/native/run.py --report # tables from results/*.csv
```

A full run rewrites `results/*.csv` and the tables below. It installs bitwuzla
into its own environment under `target/native-smt/solvers`.

## What is here

* `src/models.rs`: step and property functions written once over a `Word` trait.
  Ack, allocation, queue, monitor and lock are copied from `engine/main.rs`.
  Raft and Reno are hand ports of the extracted methods.
* `src/bfs.rs`: Stateright BFS with no depth in the state.
* `src/smt.rs`: bounded model checking over Z3 terms with one context and one solver.
* `src/race.rs`: both engines in one process, the loser stopped.
* `old_path.py`: phase timers around the unmodified Python path.

## What a verdict means

`PASS bounded=D` covers all sequences of at most D actions from the fixed initial
state, with payloads below the size argument. `PASS unbounded` means BFS exhausted
the reachable states, which covers any length for the same payloads. SMT here only
ever gives the bounded answer. In the sweep "yes" under "fixpoint within depth"
marks cells where BFS proved more than SMT did. Everything else is `UNKNOWN`.

Stateright generates a state at `target_max_depth` without checking its property,
and counts the initial state as depth 1. A bound of D therefore needs D+2 for a
plain property, which expands one layer too many. This code uses D+1 and evaluates
the property when a successor is generated.

## Encodings

Letters combine: `n` proved sufficient width instead of 32/64 bits, `f` next-state
terms substituted instead of declared, `s` simplify before assert, `q`
`SolverFor("QF_BV")` instead of the default solver, `p` push/pop per depth instead of
an activation literal, `o` one query for all depths. The original Python engine
corresponds to `qp` on the small models and `fsqp` on Raft and Reno.
In the tables `smt` is `nfsq` and `smt-best` is `nfsqo`. The latter was picked on
these same cells, so treat its margin as optimistic. It can return a longer
witness than the shortest one.

## Cancellation

Z3 is interrupted through its context handle, repeatedly, and only while a check
is running. One that lands as a check answers SAT makes the model unreadable, so
a cancelled run returns `UNKNOWN` there. Stateright has no external stop. `timeout` is fixed at start,
and `finish_when` sees only discoveries, every 1,500 states. The model therefore returns
no successors once a flag is set and records that it withheld some. A run that
withheld anything can return a replayed witness or `UNKNOWN`, never `PASS`.
Emptied actions also made Stateright panic while rebuilding a witness path, so
suppression is off during that step. A test cancels a violating run at each of its first 199 property evaluations.

Both engines share a process, so running out of memory in BFS also ends the SMT run.

## Checks

* Full prefix trees equal the original binaries for all seven models and their
  mutants, plus 7,200 Raft and Reno states from random inputs below 4,096.
* For ten encodings: at every small prefix Z3 admits the native successor, no other
  successor and no extra action. Each mutant is caught and its witness replayed.
* Each narrow width is proved by an inductive step simulation against native width,
  for sizes 1 to 16, and for powers of two up to 4,096 on Raft and Reno. Selected
  sizes confirm that one bit less is refuted. Other Raft and Reno sizes use the same formula unproved.
* Overflow in `+` or `*` is part of every query and yields `UNKNOWN`.
* Expired and cancelled runs are `UNKNOWN`.

## Results

Medians of fresh processes. "race" starts both engines at once with `nfsqo`,
"race-20ms" starts Z3 only if BFS has not finished after 20 ms. Crossovers are the
interval after which SMT stays faster at every larger size tested, for the listed depths.
Depth grows with size except on Raft and Reno.

<!-- results -->
Other processes used more than 10% of a core (at least 40 ms) in 0 of 4076 timed runs. Shorter disturbances do not show.

### Size sweep, median wall ms per process
| model-size-depth | states | fixpoint within depth | old-bfs | bfs | fix | old-smt | smt | smt-best | race | race-20ms |
|---|---|---|---|---|---|---|---|---|---|---|
| ack-4-4 | 31 | no | 3.4 | 4.9 | 5.1 | 149.8 | 16.9 | 17.2 | 13.4 | 5.1 |
| ack-6-6 | 127 | no | 3.6 | 4.5 | 5.2 | 196.3 | 23.0 | 20.8 | 14.7 | 5.0 |
| ack-8-8 | 511 | no | 4.9 | 5.1 | 5.4 | 221.0 | 44.3 | 24.2 | 14.3 | 5.4 |
| ack-10-10 | 2047 | no | 12.4 | 7.4 | 7.4 | 238.0 | 70.4 | 29.9 | 13.4 | 7.2 |
| ack-12-12 | 8191 | no | 58.7 | 15.3 | 15.5 | 336.6 | 140.9 | 38.3 | 18.2 | 15.8 |
| ack-14-14 | 32767 | no | 341.7 | 47.5 | 48.2 | 342.0 | 240.7 | 63.2 | 52.1 | 54.9 |
| ack-16-16 | 131071 | no | 2076.7 | 220.7 | 214.3 | 399.8 | 469.5 | 67.1 | 73.5 | 91.8 |
| allocation-3-3 | 27 | no | 2.8 | 4.3 | 4.5 | 130.4 | 14.9 | 15.0 | 12.9 | 4.6 |
| allocation-4-4 | 81 | no | 3.2 | 4.5 | 5.1 | 140.4 | 16.8 | 15.8 | 13.6 | 5.2 |
| allocation-5-5 | 243 | no | 3.7 | 5.1 | 5.4 | 161.6 | 19.4 | 18.7 | 13.4 | 5.3 |
| allocation-6-6 | 729 | no | 4.9 | 5.5 | 5.7 | 238.9 | 36.1 | 23.5 | 14.0 | 5.9 |
| allocation-7-7 | 2187 | no | 9.8 | 7.1 | 7.3 | 193.6 | 38.2 | 26.0 | 13.6 | 7.3 |
| allocation-8-8 | 6561 | no | 22.9 | 13.4 | 11.9 | 200.6 | 38.5 | 24.8 | 14.7 | 13.1 |
| allocation-9-9 | 19683 | no | 93.7 | 31.1 | 34.2 | 241.2 | 110.6 | 38.6 | 33.1 | 36.7 |
| allocation-10-10 | 59049 | no | 393.6 | 107.7 | 108.0 | 297.3 | 106.3 | 48.9 | 37.1 | 63.3 |
| allocation-12-12 | 531441 | no | 8446.2 | 1650.3 | 1693.4 | 267.7 | 246.4 | 44.0 | 58.2 | 76.7 |
| queue-3-5 | 64 | yes | 3.1 | 4.8 | 5.0 | 130.4 | 15.3 | 14.7 | 13.2 | 5.2 |
| queue-4-6 | 256 | yes | 3.4 | 4.9 | 4.3 | 144.0 | 17.7 | 15.8 | 13.7 | 5.1 |
| queue-5-7 | 1024 | yes | 4.8 | 5.4 | 5.6 | 168.5 | 19.0 | 17.0 | 13.9 | 5.9 |
| queue-6-8 | 4096 | yes | 9.3 | 7.0 | 6.9 | 159.6 | 18.0 | 16.2 | 12.7 | 7.9 |
| queue-7-9 | 16384 | yes | 30.1 | 15.3 | 15.4 | 160.4 | 16.3 | 18.5 | 17.9 | 14.6 |
| queue-8-10 | 65536 | yes | 161.9 | 54.0 | 68.3 | 157.2 | 20.8 | 19.0 | 22.3 | 42.0 |
| queue-9-11 | 262144 | yes | 887.4 | 344.9 | 357.6 | 184.1 | 22.4 | 17.3 | 21.9 | 46.8 |
| monitor-3-6 | 448 | yes | 3.8 | 5.1 | 4.9 | 161.3 | 20.2 | 17.6 | 14.4 | 5.5 |
| monitor-4-8 | 2048 | yes | 7.1 | 5.7 | 5.3 | 172.2 | 22.6 | 18.8 | 13.3 | 6.1 |
| monitor-5-10 | 9216 | yes | 25.7 | 8.9 | 9.4 | 164.0 | 23.2 | 18.0 | 14.3 | 9.1 |
| monitor-6-12 | 40960 | yes | 210.0 | 24.3 | 26.8 | 197.9 | 26.9 | 19.2 | 22.9 | 32.9 |
| monitor-7-14 | 180224 | yes | 1879.1 | 155.1 | 144.7 | 218.3 | 34.4 | 21.5 | 27.1 | 49.8 |
| monitor-8-16 | 786432 | yes | 13280.3 | 1097.7 | 1095.9 | 213.8 | 37.8 | 21.3 | 27.8 | 48.6 |
| lock-4-4 | 5 | yes | 2.7 | 4.6 | 4.2 | 123.1 | 14.1 | 14.1 | 12.4 | 4.3 |
| lock-8-8 | 9 | yes | 2.8 | 3.9 | 4.2 | 165.4 | 23.9 | 21.4 | 12.3 | 4.3 |
| lock-16-16 | 17 | yes | 3.3 | 4.6 | 4.5 | 328.7 | 128.6 | 71.8 | 12.2 | 4.4 |
| raft-8-6 | 5 | yes | 2.8 | 3.7 | 4.3 | 136.0 | 17.6 | 15.6 | 12.6 | 4.2 |
| raft-64-6 | 61 | yes | 3.8 | 4.4 | 4.3 | 136.0 | 21.5 | 16.6 | 12.5 | 4.6 |
| raft-128-6 | 125 | yes | 6.2 | 5.1 | 4.8 | 138.8 | 18.5 | 18.7 | 13.0 | 5.1 |
| raft-256-6 | 253 | yes | 14.2 | 6.6 | 6.7 | 139.4 | 24.9 | 18.4 | 12.9 | 7.7 |
| raft-512-6 | 509 | yes | 45.0 | 12.3 | 12.8 | 156.2 | 27.3 | 19.5 | 15.0 | 12.1 |
| raft-1024-6 | 1021 | yes | 149.7 | 35.0 | 35.0 | 155.4 | 30.9 | 19.7 | 21.0 | 34.4 |
| raft-2048-6 | 2045 | yes | 577.4 | 103.8 | 123.4 | 151.7 | 26.2 | 21.3 | 23.1 | 41.0 |
| raft-4096-6 | 4093 | yes | 2315.1 | 425.7 | 421.0 | 137.2 | 30.1 | 22.6 | 20.4 | 40.5 |
| reno-8-6 | 4 | yes | 3.1 | 4.9 | 5.0 | 240.3 | 25.2 | 21.8 | 14.1 | 5.1 |
| reno-64-6 | 85 | yes | 4.5 | 5.7 | 5.2 | 239.9 | 32.2 | 25.6 | 13.5 | 5.7 |
| reno-128-6 | 181 | yes | 6.9 | 5.5 | 6.2 | 237.7 | 32.9 | 30.5 | 13.4 | 5.6 |
| reno-256-6 | 373 | yes | 16.3 | 9.1 | 8.0 | 250.9 | 38.7 | 28.2 | 13.4 | 8.1 |
| reno-512-6 | 757 | yes | 58.1 | 19.4 | 18.6 | 247.9 | 44.6 | 31.8 | 22.8 | 18.3 |
| reno-1024-6 | 1525 | yes | 212.6 | 62.2 | 61.5 | 265.5 | 66.4 | 40.7 | 51.5 | 61.1 |
| reno-2048-6 | 3061 | yes | 942.5 | 227.6 | 228.5 | 250.6 | 85.8 | 46.2 | 48.1 | 67.8 |
| reno-4096-6 | 6133 | yes | 3512.9 | 934.9 | 942.4 | 244.9 | 148.4 | 73.3 | 68.9 | 116.0 |

### Size at which SMT becomes and stays faster
| by | model | old BFS vs old SMT | depth-free BFS vs old SMT | vs native SMT | vs native best | unbounded BFS vs native best |
|---|---|---|---|---|---|---|
| wall | ack | 14 to 16 | BFS wins throughout | BFS wins throughout | 14 to 16 | 14 to 16 |
| wall | allocation | 9 to 10 | 10 to 12 | 9 to 10 | 9 to 10 | 9 to 10 |
| wall | queue | 7 to 8 | 8 to 9 | 7 to 8 | 7 to 8 | 7 to 8 |
| wall | monitor | 5 to 6 | 7 to 8 | 6 to 7 | 5 to 6 | 5 to 6 |
| wall | lock | BFS wins throughout | BFS wins throughout | BFS wins throughout | BFS wins throughout | BFS wins throughout |
| wall | raft | 1024 to 2048 | 2048 to 4096 | 512 to 1024 | 512 to 1024 | 512 to 1024 |
| wall | reno | 1024 to 2048 | 2048 to 4096 | 1024 to 2048 | 512 to 1024 | 512 to 1024 |
| CPU | ack | 12 to 14 | BFS wins throughout | BFS wins throughout | 14 to 16 | 14 to 16 |
| CPU | allocation | 9 to 10 | 10 to 12 | 9 to 10 | 9 to 10 | 9 to 10 |
| CPU | queue | 7 to 8 | 8 to 9 | 7 to 8 | 7 to 8 | 7 to 8 |
| CPU | monitor | 5 to 6 | 7 to 8 | 6 to 7 | 5 to 6 | 5 to 6 |
| CPU | lock | BFS wins throughout | BFS wins throughout | BFS wins throughout | BFS wins throughout | BFS wins throughout |
| CPU | raft | 1024 to 2048 | 2048 to 4096 | 512 to 1024 | 512 to 1024 | 512 to 1024 |
| CPU | reno | 1024 to 2048 | 2048 to 4096 | 1024 to 2048 | 512 to 1024 | 512 to 1024 |

### Cost of racing on small problems, ms
| case | bfs wall | smt-best wall | race wall | race 20 ms late wall | race: verdict at | race: then loser stops in | bfs CPU | smt-best CPU | race CPU | race 20 ms late CPU |
|---|---|---|---|---|---|---|---|---|---|---|
| ack-4-4 | 4.9 | 17.2 | 13.4 | 5.1 | 0.8 | 7.5 | 4.6 | 16.6 | 13.4 | 4.8 |
| ack-6-6 | 4.5 | 20.8 | 14.7 | 5.0 | 0.8 | 7.7 | 4.1 | 19.9 | 14.5 | 4.6 |
| ack-8-8 | 5.1 | 24.2 | 14.3 | 5.4 | 1.2 | 7.2 | 4.7 | 23.5 | 14.9 | 5.0 |
| ack-10-10 | 7.4 | 29.9 | 13.4 | 7.2 | 2.8 | 5.2 | 6.9 | 29.3 | 15.4 | 6.7 |
| ack-12-12 | 15.3 | 38.3 | 18.2 | 15.8 | 10.9 | 0.9 | 14.5 | 37.3 | 28.3 | 15.3 |
| allocation-3-3 | 4.3 | 15.0 | 12.9 | 4.6 | 0.8 | 7.2 | 3.9 | 14.3 | 13.0 | 4.2 |
| allocation-4-4 | 4.5 | 15.8 | 13.6 | 5.2 | 0.8 | 7.5 | 4.1 | 15.0 | 13.6 | 4.7 |
| allocation-5-5 | 5.1 | 18.7 | 13.4 | 5.3 | 1.0 | 6.9 | 4.6 | 17.9 | 13.6 | 4.7 |
| allocation-6-6 | 5.5 | 23.5 | 14.0 | 5.9 | 1.5 | 7.1 | 5.0 | 23.0 | 14.7 | 5.2 |
| allocation-7-7 | 7.1 | 26.0 | 13.6 | 7.3 | 2.9 | 5.0 | 6.6 | 24.9 | 15.7 | 6.9 |
| allocation-8-8 | 13.4 | 24.8 | 14.7 | 13.1 | 8.9 | 0.6 | 12.9 | 24.2 | 23.1 | 12.4 |
| queue-3-5 | 4.8 | 14.7 | 13.2 | 5.2 | 0.8 | 7.1 | 4.5 | 13.9 | 13.2 | 4.7 |
| queue-4-6 | 4.9 | 15.8 | 13.7 | 5.1 | 0.9 | 7.3 | 4.5 | 14.7 | 14.0 | 4.5 |
| queue-5-7 | 5.4 | 17.0 | 13.9 | 5.9 | 1.4 | 7.1 | 5.0 | 16.1 | 14.5 | 5.3 |
| queue-6-8 | 7.0 | 16.2 | 12.7 | 7.9 | 3.1 | 5.1 | 6.4 | 15.5 | 15.1 | 7.5 |
| queue-7-9 | 15.3 | 18.5 | 17.9 | 14.6 | 10.9 | 0.9 | 14.8 | 17.9 | 28.4 | 14.0 |
| queue-8-10 | 54.0 | 19.0 | 22.3 | 42.0 | 13.2 | 2.4 | 53.1 | 18.4 | 34.5 | 54.1 |
| queue-9-11 | 344.9 | 17.3 | 21.9 | 46.8 | 13.9 | 2.1 | 344.3 | 16.8 | 35.2 | 61.1 |
| monitor-3-6 | 5.1 | 17.6 | 14.4 | 5.5 | 1.0 | 8.1 | 4.5 | 17.0 | 14.6 | 5.0 |
| monitor-4-8 | 5.7 | 18.8 | 13.3 | 6.1 | 1.7 | 6.4 | 5.2 | 18.2 | 14.0 | 5.6 |
| monitor-5-10 | 8.9 | 18.0 | 14.3 | 9.1 | 4.9 | 3.5 | 8.4 | 17.4 | 18.3 | 8.5 |
| monitor-6-12 | 24.3 | 19.2 | 22.9 | 32.9 | 15.5 | 1.1 | 23.6 | 18.2 | 38.3 | 33.1 |
| monitor-7-14 | 155.1 | 21.5 | 27.1 | 49.8 | 18.2 | 3.3 | 151.0 | 20.9 | 44.9 | 67.5 |
| monitor-8-16 | 1097.7 | 21.3 | 27.8 | 48.6 | 17.6 | 3.4 | 1097.1 | 20.8 | 44.9 | 65.7 |
| lock-4-4 | 4.6 | 14.1 | 12.4 | 4.3 | 0.8 | 7.1 | 4.2 | 13.5 | 12.3 | 4.0 |
| lock-8-8 | 3.9 | 21.4 | 12.3 | 4.3 | 0.8 | 6.9 | 3.6 | 20.8 | 12.6 | 4.1 |
| lock-16-16 | 4.6 | 71.8 | 12.2 | 4.4 | 0.8 | 6.6 | 4.3 | 71.1 | 12.4 | 4.3 |
| raft-8-6 | 3.7 | 15.6 | 12.6 | 4.2 | 0.7 | 6.8 | 3.4 | 15.1 | 12.6 | 4.0 |
| raft-64-6 | 4.4 | 16.6 | 12.5 | 4.6 | 0.8 | 6.8 | 4.0 | 16.1 | 12.6 | 4.2 |
| raft-128-6 | 5.1 | 18.7 | 13.0 | 5.1 | 1.3 | 6.9 | 4.5 | 18.1 | 13.8 | 4.6 |
| raft-256-6 | 6.6 | 18.4 | 12.9 | 7.7 | 2.8 | 5.1 | 6.0 | 17.8 | 15.2 | 7.2 |
| raft-512-6 | 12.3 | 19.5 | 15.0 | 12.1 | 9.0 | 0.8 | 11.6 | 18.7 | 23.3 | 11.5 |
| raft-1024-6 | 35.0 | 19.7 | 21.0 | 34.4 | 14.5 | 0.4 | 34.5 | 19.0 | 34.4 | 40.5 |
| raft-2048-6 | 103.8 | 21.3 | 23.1 | 41.0 | 16.8 | 0.5 | 103.0 | 20.3 | 39.2 | 55.0 |
| raft-4096-6 | 425.7 | 22.6 | 20.4 | 40.5 | 13.0 | 0.6 | 422.4 | 22.0 | 33.0 | 52.7 |
| reno-8-6 | 4.9 | 21.8 | 14.1 | 5.1 | 1.0 | 7.8 | 4.6 | 21.5 | 14.1 | 4.6 |
| reno-64-6 | 5.7 | 25.6 | 13.5 | 5.7 | 1.1 | 7.7 | 5.2 | 24.9 | 13.9 | 5.2 |
| reno-128-6 | 5.5 | 30.5 | 13.4 | 5.6 | 1.8 | 6.9 | 5.0 | 29.8 | 14.1 | 5.2 |
| reno-256-6 | 9.1 | 28.2 | 13.4 | 8.1 | 4.5 | 3.9 | 8.6 | 27.6 | 17.6 | 7.7 |
| reno-512-6 | 19.4 | 31.8 | 22.8 | 18.3 | 16.8 | 0.8 | 19.0 | 31.1 | 39.1 | 18.0 |

### Fixed costs, ms
| step | wall | of which Z3 check |
|---|---|---|
| start: noop | 3.5 |  |
| start: context | 13.5 |  |
| start: python | 16.0 |  |
| start: python+z3 | 92.5 |  |
| first check: one q | 13.0 | 0.3 |
| first check: one - | 15.7 | 0.8 |
| first check: square q | 238.6 | 221.9 |
| first check: square - | 233.1 | 217.1 |

### Where the time goes, ms
| case | path | wall | process start and exit | import z3 | emit | parse | context | unroll | solve |
|---|---|---|---|---|---|---|---|---|---|
| ack-4-4 | old-smt | 172.1 | 49.6 | 69.5 | 2.2 | 11.9 |  | 10.8 | 9.0 |
| ack-4-4 | nfsq | 18.7 | 6.1 |  |  |  | 7.4 | 1.4 | 3.7 |
| ack-4-4 | nfsqo | 17.8 | 6.3 |  |  |  | 7.9 | 1.3 | 1.9 |
| lock-4-4 | old-smt | 161.2 | 46.6 | 69.2 | 2.1 | 11.6 |  | 7.5 | 8.2 |
| lock-4-4 | nfsq | 15.8 | 4.6 |  |  |  | 7.8 | 1.0 | 2.3 |
| lock-4-4 | nfsqo | 13.7 | 4.8 |  |  |  | 6.6 | 0.9 | 1.2 |
| raft-8-6 | old-smt | 153.5 | 46.2 | 57.6 | 0.0 | 9.9 |  | 6.2 | 16.9 |
| raft-8-6 | nfsq | 18.4 | 4.7 |  |  |  | 7.2 | 2.0 | 4.0 |
| raft-8-6 | nfsqo | 17.4 | 5.6 |  |  |  | 7.6 | 2.0 | 2.2 |
| reno-8-6 | old-smt | 276.5 | 51.5 | 69.7 | 0.0 | 11.9 |  | 16.8 | 65.8 |
| reno-8-6 | nfsq | 24.4 | 5.1 |  |  |  | 7.2 | 3.8 | 8.0 |
| reno-8-6 | nfsqo | 18.2 | 5.4 |  |  |  | 7.6 | 3.0 | 2.6 |
| ack-10-10 | old-smt | 245.7 | 47.5 | 59.0 | 2.0 | 10.4 |  | 24.0 | 63.0 |
| ack-10-10 | nfsq | 68.1 | 5.1 |  |  |  | 6.8 | 2.9 | 51.2 |
| ack-10-10 | nfsqo | 28.8 | 4.9 |  |  |  | 7.1 | 2.0 | 14.0 |
| allocation-8-8 | old-smt | 225.0 | 44.3 | 56.0 | 2.2 | 10.2 |  | 19.3 | 59.5 |
| allocation-8-8 | nfsq | 46.8 | 6.5 |  |  |  | 7.9 | 2.8 | 27.7 |
| allocation-8-8 | nfsqo | 29.1 | 5.7 |  |  |  | 8.0 | 2.4 | 12.4 |
| queue-8-10 | old-smt | 175.5 | 52.4 | 60.1 | 2.2 | 9.9 |  | 12.3 | 17.0 |
| queue-8-10 | nfsq | 19.2 | 6.2 |  |  |  | 7.2 | 3.8 | 2.7 |
| queue-8-10 | nfsqo | 18.1 | 5.7 |  |  |  | 7.4 | 4.2 | 0.6 |
| monitor-6-12 | old-smt | 206.4 | 49.2 | 60.6 | 2.3 | 11.5 |  | 42.8 | 10.5 |
| monitor-6-12 | nfsq | 27.1 | 5.9 |  |  |  | 6.8 | 4.3 | 9.8 |
| monitor-6-12 | nfsqo | 22.4 | 6.6 |  |  |  | 7.8 | 4.6 | 3.0 |
| lock-16-16 | old-smt | 369.3 | 43.5 | 62.8 | 2.1 | 10.4 |  | 29.1 | 169.9 |
| lock-16-16 | nfsq | 155.2 | 7.0 |  |  |  | 7.0 | 3.9 | 133.7 |
| lock-16-16 | nfsqo | 82.6 | 5.8 |  |  |  | 7.0 | 2.7 | 65.5 |
| raft-512-6 | old-smt | 186.5 | 58.4 | 70.4 | 0.0 | 10.9 |  | 7.7 | 21.8 |
| raft-512-6 | nfsq | 29.5 | 5.5 |  |  |  | 7.5 | 2.1 | 14.0 |
| raft-512-6 | nfsqo | 20.1 | 5.3 |  |  |  | 7.6 | 2.1 | 4.9 |
| reno-512-6 | old-smt | 293.4 | 58.0 | 61.1 | 0.0 | 11.4 |  | 13.8 | 97.6 |
| reno-512-6 | nfsq | 50.5 | 5.8 |  |  |  | 7.5 | 4.0 | 31.9 |
| reno-512-6 | nfsqo | 36.4 | 5.9 |  |  |  | 7.8 | 3.2 | 18.2 |
| allocation-12-12 | old-smt | 305.7 | 57.2 | 69.6 | 2.1 | 11.5 |  | 24.9 | 95.3 |
| allocation-12-12 | nfsq | 277.2 | 6.3 |  |  |  | 7.5 | 4.4 | 254.2 |
| allocation-12-12 | nfsqo | 44.6 | 5.5 |  |  |  | 7.3 | 2.5 | 27.9 |
| reno-4096-6 | old-smt | 290.5 | 52.2 | 59.4 | 0.0 | 10.3 |  | 14.6 | 101.2 |
| reno-4096-6 | nfsq | 161.3 | 6.4 |  |  |  | 7.7 | 4.7 | 141.2 |
| reno-4096-6 | nfsqo | 85.8 | 5.9 |  |  |  | 7.1 | 3.6 | 68.9 |

### Speedup of unroll+solve from switching one option on, geometric mean over the other options
| option | all | ack-10-10 | allocation-8-8 | queue-8-10 | monitor-6-12 | lock-16-16 | raft-512-6 | reno-512-6 | allocation-12-12 | reno-4096-6 |
|---|---|---|---|---|---|---|---|---|---|---|
| narrow width | 2.08x | 2.94x | 3.27x | 1.39x | 1.49x | 2.05x | 2.19x | 2.62x | 2.63x | 1.17x |
| functional unrolling | 1.43x | 0.73x | 1.14x | 5.60x | 1.91x | 1.11x | 1.11x | 1.37x | 1.21x | 1.33x |
| simplify | 1.02x | 0.97x | 1.19x | 0.95x | 0.94x | 0.99x | 0.98x | 0.98x | 1.12x | 1.08x |
| QF_BV solver | 2.04x | 2.09x | 4.56x | 2.42x | 1.36x | 1.71x | 1.21x | 1.56x | 5.01x | 1.20x |
| one query for all depths | 0.92x | 0.89x | 0.70x | 1.05x | 1.69x | 0.48x | 1.11x | 1.17x | 0.56x | 1.21x |

### Unroll+solve ms by encoding (six best by geometric mean, then references)
| encoding | mean | ack-10-10 | allocation-8-8 | queue-8-10 | monitor-6-12 | lock-16-16 | raft-512-6 | reno-512-6 | allocation-12-12 | reno-4096-6 |
|---|---|---|---|---|---|---|---|---|---|---|
| `nfsqo` | 17.5 | 21.0 | 13.2 | 4.9 | 6.6 | 66.4 | 6.6 | 23.6 | 29.5 | 56.6 |
| `nfqo` | 17.7 | 24.2 | 17.7 | 5.1 | 5.5 | 55.3 | 5.7 | 23.4 | 29.6 | 64.8 |
| `nqo` | 23.7 | 18.1 | 26.7 | 7.5 | 8.5 | 65.3 | 13.9 | 25.8 | 53.1 | 61.6 |
| `nsq` | 25.6 | 22.5 | 24.4 | 12.2 | 10.8 | 39.3 | 10.3 | 35.3 | 52.6 | 85.2 |
| `fsqo` | 27.1 | 29.8 | 25.2 | 6.4 | 10.0 | 84.6 | 15.0 | 42.6 | 53.2 | 58.6 |
| `fqo` | 27.6 | 34.4 | 24.1 | 4.7 | 7.2 | 154.8 | 14.5 | 51.2 | 56.1 | 49.9 |
| `nfsq` | 43.2 | 58.7 | 29.6 | 6.9 | 14.1 | 120.9 | 16.8 | 39.9 | 275.6 | 139.3 |
| `-` | 99.5 | 67.5 | 222.7 | 62.6 | 37.1 | 101.2 | 29.6 | 118.5 | 417.1 | 185.0 |
| `qp` | 58.0 | 49.1 | 44.8 | 20.5 | 19.0 | 96.3 | 34.1 | 174.7 | 108.4 | 139.1 |
| `fsqp` | 155.5 | 184.7 | 409.6 | 9.6 | 25.1 | 973.6 | 28.9 | 151.0 | 4000.7 | 172.0 |
| `nfsqp` | 95.5 | 77.6 | 255.0 | 8.3 | 13.2 | 500.5 | 12.8 | 52.5 | 3421.5 | 266.2 |

### Same SMT-LIB file, one query, ms (parse / solve, process start excluded)
| case and encoding | z3 | bitwuzla |
|---|---|---|
| ack-10-10 nfs | 9.8 / 19.1 | 1.4 / 12.5 |
| ack-10-10 f | 10.1 / 34.1 | 1.6 / 20.9 |
| allocation-8-8 nfs | 9.5 / 23.9 | 0.7 / 7.1 |
| allocation-8-8 f | 9.7 / 35.3 | 1.2 / 26.0 |
| queue-8-10 nfs | 9.0 / 0.2 | 0.5 / 0.2 |
| queue-8-10 f | 9.5 / 4.3 | 1.0 / 7.9 |
| monitor-6-12 nfs | 9.3 / 9.3 | 2.2 / 17.9 |
| monitor-6-12 f | 10.4 / 11.7 | 2.6 / 18.9 |
| lock-16-16 nfs | 9.5 / 82.7 | 1.7 / 55.3 |
| lock-16-16 f | 10.9 / 80.7 | 2.2 / 99.7 |
| raft-512-6 nfs | 9.0 / 10.5 | 0.8 / 4.2 |
| raft-512-6 f | 8.7 / 18.9 | 0.7 / 7.7 |
| reno-512-6 nfs | 8.7 / 25.0 | 1.1 / 15.0 |
| reno-512-6 f | 9.3 / 53.8 | 1.1 / 94.7 |
| allocation-12-12 nfs | 8.5 / 35.7 | 1.0 / 59.6 |
| allocation-12-12 f | 9.3 / 60.1 | 1.6 / 82.9 |
| reno-4096-6 nfs | 8.9 / 72.1 | 1.2 / 15.8 |
| reno-4096-6 f | 8.8 / 61.5 | 1.0 / 67.6 |

### Callgrind, millions of guest instructions
| case | noop | context | bfs | smt | smt-best |
|---|---|---|---|---|---|
| start | 3.3 | 8.4 |  |  |  |
| ack-12-12 |  |  | 56.5 | 733.4 | 151.6 |
| allocation-7-7 |  |  | 15.4 | 87.4 | 73.2 |
| queue-7-9 |  |  | 51.6 | 32.7 | 27.3 |
| raft-256-6 |  |  | 13.9 | 71.8 | 38.5 |
| reno-256-6 |  |  | 30.0 | 166.2 | 108.8 |
<!-- /results -->
