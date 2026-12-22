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
Other processes used more than 10% of a core (at least 40 ms) in 3203 of 4076 timed runs. Shorter disturbances do not show.

### Size sweep, median wall ms per process
| model-size-depth | states | fixpoint within depth | old-bfs | bfs | fix | old-smt | smt | smt-best | race | race-20ms |
|---|---|---|---|---|---|---|---|---|---|---|
| ack-4-4 | 31 | no | 11.6 | 7.9 | 11.7 | 297.7 | 40.2 | 35.6 | 37.4 | 22.1 |
| ack-6-6 | 127 | no | 11.9 | 8.0 | 15.3 | 273.7 | 46.5 | 40.8 | 31.1 | 25.6 |
| ack-8-8 | 511 | no | 7.1 | 8.3 | 7.9 | 274.8 | 58.8 | 30.0 | 24.6 | 6.8 |
| ack-10-10 | 2047 | no | 17.0 | 7.7 | 11.0 | 315.7 | 88.1 | 39.6 | 23.0 | 9.8 |
| ack-12-12 | 8191 | no | 76.7 | 18.3 | 17.8 | 410.2 | 179.0 | 51.0 | 34.2 | 19.8 |
| ack-14-14 | 32767 | no | 509.2 | 66.1 | 126.7 | 428.0 | 323.6 | 89.5 | 178.4 | 142.7 |
| ack-16-16 | 131071 | no | 3998.7 | 373.5 | 432.6 | 626.3 | 756.8 | 123.3 | 206.8 | 274.9 |
| allocation-3-3 | 27 | no | 2.8 | 15.8 | 5.8 | 191.4 | 22.1 | 12.4 | 20.0 | 14.2 |
| allocation-4-4 | 81 | no | 11.7 | 11.7 | 15.8 | 308.5 | 35.1 | 29.0 | 35.3 | 19.0 |
| allocation-5-5 | 243 | no | 4.9 | 10.1 | 17.1 | 354.7 | 43.9 | 39.4 | 35.6 | 18.5 |
| allocation-6-6 | 729 | no | 11.7 | 12.6 | 22.8 | 407.0 | 98.6 | 40.0 | 43.1 | 30.5 |
| allocation-7-7 | 2187 | no | 16.3 | 19.7 | 15.7 | 360.1 | 73.5 | 47.6 | 31.6 | 14.6 |
| allocation-8-8 | 6561 | no | 39.7 | 20.7 | 19.7 | 369.9 | 65.4 | 43.6 | 55.0 | 22.8 |
| allocation-9-9 | 19683 | no | 237.4 | 56.8 | 54.7 | 418.8 | 212.1 | 59.6 | 100.8 | 120.2 |
| allocation-10-10 | 59049 | no | 803.8 | 266.7 | 176.0 | 441.6 | 201.0 | 76.4 | 120.7 | 152.4 |
| allocation-12-12 | 531441 | no | 8979.1 | 1872.7 | 1977.5 | 291.2 | 348.4 | 65.9 | 135.3 | 135.9 |
| queue-3-5 | 64 | yes | 1.8 | 2.7 | 2.7 | 116.7 | 11.6 | 10.9 | 11.7 | 3.0 |
| queue-4-6 | 256 | yes | 2.1 | 2.8 | 2.8 | 126.9 | 13.1 | 12.1 | 12.4 | 3.0 |
| queue-5-7 | 1024 | yes | 14.9 | 11.5 | 8.7 | 164.4 | 23.2 | 19.0 | 15.9 | 14.4 |
| queue-6-8 | 4096 | yes | 18.4 | 12.4 | 11.6 | 198.3 | 25.6 | 18.4 | 19.6 | 8.5 |
| queue-7-9 | 16384 | yes | 50.3 | 27.7 | 29.5 | 206.2 | 31.6 | 26.3 | 30.8 | 21.9 |
| queue-8-10 | 65536 | yes | 194.8 | 67.2 | 90.5 | 198.0 | 26.2 | 27.8 | 38.2 | 52.1 |
| queue-9-11 | 262144 | yes | 1077.3 | 361.5 | 378.1 | 217.1 | 26.9 | 32.2 | 51.3 | 77.4 |
| monitor-3-6 | 448 | yes | 3.0 | 11.5 | 11.8 | 152.4 | 20.3 | 13.4 | 14.3 | 7.7 |
| monitor-4-8 | 2048 | yes | 6.0 | 4.9 | 4.6 | 161.6 | 18.5 | 15.4 | 13.2 | 5.4 |
| monitor-5-10 | 9216 | yes | 19.8 | 6.4 | 6.4 | 156.7 | 17.9 | 14.0 | 14.5 | 10.4 |
| monitor-6-12 | 40960 | yes | 167.0 | 20.4 | 19.6 | 166.1 | 21.5 | 16.2 | 19.5 | 22.2 |
| monitor-7-14 | 180224 | yes | 1685.7 | 136.8 | 122.3 | 190.5 | 31.4 | 19.2 | 24.3 | 43.6 |
| monitor-8-16 | 786432 | yes | 13339.3 | 1066.7 | 1046.0 | 222.9 | 49.1 | 22.4 | 28.8 | 67.8 |
| lock-4-4 | 5 | yes | 3.7 | 8.1 | 3.5 | 134.5 | 13.4 | 12.5 | 14.5 | 8.2 |
| lock-8-8 | 9 | yes | 2.1 | 2.7 | 2.9 | 146.6 | 18.2 | 18.2 | 11.4 | 6.7 |
| lock-16-16 | 17 | yes | 3.0 | 2.9 | 3.2 | 334.6 | 134.1 | 71.7 | 14.2 | 4.7 |
| raft-8-6 | 5 | yes | 2.2 | 2.9 | 2.8 | 132.2 | 15.8 | 14.2 | 14.1 | 6.0 |
| raft-64-6 | 61 | yes | 2.9 | 3.3 | 3.0 | 135.2 | 19.9 | 15.2 | 12.1 | 6.6 |
| raft-128-6 | 125 | yes | 12.6 | 13.9 | 11.2 | 252.1 | 31.5 | 27.3 | 27.6 | 17.2 |
| raft-256-6 | 253 | yes | 22.3 | 6.1 | 5.5 | 190.6 | 22.7 | 16.1 | 15.1 | 13.0 |
| raft-512-6 | 509 | yes | 37.6 | 10.3 | 10.5 | 132.8 | 26.5 | 17.8 | 13.6 | 10.6 |
| raft-1024-6 | 1021 | yes | 135.0 | 29.1 | 28.7 | 135.8 | 26.3 | 17.7 | 17.6 | 34.0 |
| raft-2048-6 | 2045 | yes | 563.8 | 100.8 | 102.0 | 123.6 | 22.9 | 16.4 | 21.7 | 55.4 |
| raft-4096-6 | 4093 | yes | 2174.0 | 397.9 | 391.9 | 129.5 | 24.8 | 15.9 | 19.5 | 42.8 |
| reno-8-6 | 4 | yes | 2.7 | 3.6 | 3.9 | 203.2 | 22.3 | 16.9 | 12.2 | 4.8 |
| reno-64-6 | 85 | yes | 3.4 | 3.4 | 3.7 | 236.9 | 29.9 | 22.8 | 12.4 | 4.1 |
| reno-128-6 | 181 | yes | 6.1 | 4.7 | 4.2 | 217.4 | 31.9 | 26.0 | 12.5 | 5.5 |
| reno-256-6 | 373 | yes | 48.1 | 16.5 | 8.7 | 308.6 | 43.9 | 37.2 | 22.8 | 13.9 |
| reno-512-6 | 757 | yes | 107.8 | 17.7 | 29.7 | 260.0 | 42.5 | 28.7 | 34.1 | 19.4 |
| reno-1024-6 | 1525 | yes | 326.5 | 139.1 | 143.8 | 348.7 | 98.8 | 56.1 | 139.6 | 153.0 |
| reno-2048-6 | 3061 | yes | 1081.8 | 366.4 | 230.5 | 244.1 | 81.8 | 54.8 | 69.2 | 133.4 |
| reno-4096-6 | 6133 | yes | 3482.7 | 952.7 | 921.3 | 241.2 | 194.5 | 89.5 | 93.5 | 156.3 |

### Size at which SMT becomes and stays faster
| by | model | old BFS vs old SMT | depth-free BFS vs old SMT | vs native SMT | vs native best | unbounded BFS vs native best |
|---|---|---|---|---|---|---|
| wall | ack | 12 to 14 | BFS wins throughout | BFS wins throughout | 14 to 16 | 12 to 14 |
| wall | allocation | 9 to 10 | 10 to 12 | 9 to 10 | 9 to 10 | 9 to 10 |
| wall | queue | 8 to 9 | 8 to 9 | 7 to 8 | 6 to 7 | 6 to 7 |
| wall | monitor | 5 to 6 | 7 to 8 | 6 to 7 | 5 to 6 | 5 to 6 |
| wall | lock | BFS wins throughout | BFS wins throughout | BFS wins throughout | BFS wins throughout | BFS wins throughout |
| wall | raft | 1024 to 2048 | 2048 to 4096 | 512 to 1024 | 512 to 1024 | 512 to 1024 |
| wall | reno | 1024 to 2048 | 1024 to 2048 | 512 to 1024 | 512 to 1024 | 256 to 512 |
| CPU | ack | 12 to 14 | BFS wins throughout | BFS wins throughout | 14 to 16 | 14 to 16 |
| CPU | allocation | 9 to 10 | 10 to 12 | 9 to 10 | 8 to 9 | 8 to 9 |
| CPU | queue | 8 to 9 | 8 to 9 | 7 to 8 | 7 to 8 | 7 to 8 |
| CPU | monitor | 5 to 6 | 7 to 8 | 6 to 7 | 5 to 6 | 5 to 6 |
| CPU | lock | BFS wins throughout | BFS wins throughout | BFS wins throughout | BFS wins throughout | BFS wins throughout |
| CPU | raft | 1024 to 2048 | 2048 to 4096 | 512 to 1024 | 512 to 1024 | 512 to 1024 |
| CPU | reno | 1024 to 2048 | 2048 to 4096 | 1024 to 2048 | 512 to 1024 | 512 to 1024 |

### Cost of racing on small problems, ms
| case | bfs wall | smt-best wall | race wall | race 20 ms late wall | race: verdict at | race: then loser stops in | bfs CPU | smt-best CPU | race CPU | race 20 ms late CPU |
|---|---|---|---|---|---|---|---|---|---|---|
| ack-4-4 | 7.9 | 35.6 | 37.4 | 22.1 | 13.9 | 20.6 | 2.7 | 14.5 | 13.2 | 3.0 |
| ack-6-6 | 8.0 | 40.8 | 31.1 | 25.6 | 17.1 | 8.9 | 2.8 | 16.2 | 15.6 | 3.1 |
| ack-8-8 | 8.3 | 30.0 | 24.6 | 6.8 | 7.6 | 12.2 | 2.9 | 18.2 | 12.9 | 3.0 |
| ack-10-10 | 7.7 | 39.6 | 23.0 | 9.8 | 7.0 | 6.5 | 4.0 | 24.4 | 13.1 | 4.1 |
| ack-12-12 | 18.3 | 51.0 | 34.2 | 19.8 | 30.1 | 0.6 | 10.6 | 32.3 | 21.4 | 10.6 |
| allocation-3-3 | 15.8 | 12.4 | 20.0 | 14.2 | 2.1 | 8.4 | 2.6 | 11.5 | 11.3 | 2.8 |
| allocation-4-4 | 11.7 | 29.0 | 35.3 | 19.0 | 14.2 | 15.9 | 2.7 | 13.2 | 13.1 | 2.9 |
| allocation-5-5 | 10.1 | 39.4 | 35.6 | 18.5 | 11.2 | 12.5 | 2.8 | 16.5 | 14.0 | 3.2 |
| allocation-6-6 | 12.6 | 40.0 | 43.1 | 30.5 | 14.9 | 24.1 | 3.4 | 17.3 | 14.5 | 3.6 |
| allocation-7-7 | 19.7 | 47.6 | 31.6 | 14.6 | 10.3 | 16.6 | 4.4 | 21.3 | 14.2 | 4.7 |
| allocation-8-8 | 20.7 | 43.6 | 55.0 | 22.8 | 30.0 | 9.4 | 8.2 | 20.6 | 25.7 | 8.9 |
| queue-3-5 | 2.7 | 10.9 | 11.7 | 3.0 | 1.1 | 7.4 | 2.3 | 10.4 | 10.1 | 2.5 |
| queue-4-6 | 2.8 | 12.1 | 12.4 | 3.0 | 2.8 | 6.5 | 2.3 | 11.6 | 11.7 | 2.5 |
| queue-5-7 | 11.5 | 19.0 | 15.9 | 14.4 | 6.7 | 6.9 | 2.9 | 12.9 | 13.1 | 3.1 |
| queue-6-8 | 12.4 | 18.4 | 19.6 | 8.5 | 8.3 | 6.3 | 4.4 | 12.6 | 14.0 | 4.4 |
| queue-7-9 | 27.7 | 26.3 | 30.8 | 21.9 | 23.6 | 1.8 | 11.2 | 13.6 | 21.6 | 13.5 |
| queue-8-10 | 67.2 | 27.8 | 38.2 | 52.1 | 26.5 | 1.9 | 51.3 | 14.1 | 23.6 | 29.5 |
| monitor-3-6 | 11.5 | 13.4 | 14.3 | 7.7 | 7.5 | 4.3 | 2.8 | 12.5 | 11.8 | 3.1 |
| monitor-4-8 | 4.9 | 15.4 | 13.2 | 5.4 | 1.5 | 7.1 | 4.4 | 14.7 | 14.2 | 5.0 |
| monitor-5-10 | 6.4 | 14.0 | 14.5 | 10.4 | 10.0 | 0.7 | 5.8 | 13.4 | 16.9 | 6.2 |
| monitor-6-12 | 20.4 | 16.2 | 19.5 | 22.2 | 12.3 | 1.0 | 20.0 | 15.5 | 20.6 | 21.7 |
| monitor-7-14 | 136.8 | 19.2 | 24.3 | 43.6 | 15.1 | 2.9 | 136.0 | 18.4 | 38.5 | 57.6 |
| monitor-8-16 | 1066.7 | 22.4 | 28.8 | 67.8 | 20.4 | 3.2 | 1065.1 | 20.0 | 42.4 | 65.2 |
| lock-4-4 | 8.1 | 12.5 | 14.5 | 8.2 | 5.1 | 4.2 | 2.8 | 11.9 | 11.8 | 3.0 |
| lock-8-8 | 2.7 | 18.2 | 11.4 | 6.7 | 5.3 | 3.7 | 2.2 | 17.6 | 10.8 | 2.5 |
| lock-16-16 | 2.9 | 71.7 | 14.2 | 4.7 | 6.2 | 4.1 | 2.5 | 70.8 | 13.6 | 2.9 |
| raft-8-6 | 2.9 | 14.2 | 14.1 | 6.0 | 5.4 | 4.3 | 2.5 | 13.5 | 13.2 | 2.9 |
| raft-64-6 | 3.3 | 15.2 | 12.1 | 6.6 | 7.7 | 0.6 | 2.8 | 14.6 | 11.8 | 3.1 |
| raft-128-6 | 13.9 | 27.3 | 27.6 | 17.2 | 7.4 | 7.8 | 3.5 | 18.4 | 15.9 | 3.8 |
| raft-256-6 | 6.1 | 16.1 | 15.1 | 13.0 | 6.5 | 3.2 | 4.4 | 15.5 | 15.6 | 4.9 |
| raft-512-6 | 10.3 | 17.8 | 13.6 | 10.6 | 7.1 | 1.4 | 9.7 | 17.1 | 20.2 | 10.3 |
| raft-1024-6 | 29.1 | 17.7 | 17.6 | 34.0 | 12.8 | 0.2 | 28.6 | 17.3 | 29.3 | 39.5 |
| raft-2048-6 | 100.8 | 16.4 | 21.7 | 55.4 | 13.4 | 3.4 | 98.6 | 15.8 | 21.4 | 52.3 |
| raft-4096-6 | 397.9 | 15.9 | 19.5 | 42.8 | 12.9 | 0.6 | 392.8 | 15.3 | 24.1 | 51.1 |
| reno-8-6 | 3.6 | 16.9 | 12.2 | 4.8 | 0.5 | 7.2 | 3.1 | 16.1 | 12.0 | 4.0 |
| reno-64-6 | 3.4 | 22.8 | 12.4 | 4.1 | 0.8 | 7.1 | 3.1 | 22.3 | 12.3 | 3.7 |
| reno-128-6 | 4.7 | 26.0 | 12.5 | 5.5 | 1.3 | 6.7 | 4.4 | 25.5 | 12.9 | 4.9 |
| reno-256-6 | 16.5 | 37.2 | 22.8 | 13.9 | 11.1 | 4.2 | 6.3 | 26.1 | 15.8 | 6.5 |
| reno-512-6 | 17.7 | 28.7 | 34.1 | 19.4 | 25.7 | 1.0 | 16.5 | 28.0 | 33.8 | 17.1 |

### Fixed costs, ms
| step | wall | of which Z3 check |
|---|---|---|
| start: noop | 3.1 |  |
| start: context | 10.2 |  |
| start: python | 13.0 |  |
| start: python+z3 | 75.2 |  |
| first check: one q | 11.1 | 0.2 |
| first check: one - | 11.2 | 0.6 |
| first check: square q | 192.7 | 181.1 |
| first check: square - | 189.7 | 177.8 |

### Where the time goes, ms
| case | path | wall | process start and exit | import z3 | emit | parse | context | unroll | solve |
|---|---|---|---|---|---|---|---|---|---|
| ack-4-4 | old-smt | 124.9 | 35.7 | 51.1 | 1.9 | 9.5 |  | 7.7 | 7.1 |
| ack-4-4 | nfsq | 14.6 | 4.4 |  |  |  | 6.3 | 1.1 | 2.7 |
| ack-4-4 | nfsqo | 12.3 | 3.6 |  |  |  | 6.2 | 0.9 | 1.3 |
| lock-4-4 | old-smt | 120.0 | 35.6 | 48.6 | 1.8 | 9.1 |  | 5.3 | 6.7 |
| lock-4-4 | nfsq | 12.6 | 3.7 |  |  |  | 6.2 | 0.8 | 1.8 |
| lock-4-4 | nfsqo | 13.5 | 4.3 |  |  |  | 7.0 | 0.9 | 1.2 |
| raft-8-6 | old-smt | 135.3 | 38.5 | 52.8 | 0.0 | 9.2 |  | 5.5 | 14.1 |
| raft-8-6 | nfsq | 16.5 | 4.5 |  |  |  | 6.4 | 1.7 | 3.5 |
| raft-8-6 | nfsqo | 14.8 | 4.7 |  |  |  | 6.5 | 1.6 | 1.6 |
| reno-8-6 | old-smt | 200.0 | 39.8 | 53.3 | 0.0 | 9.4 |  | 12.4 | 46.5 |
| reno-8-6 | nfsq | 19.7 | 3.8 |  |  |  | 6.1 | 3.0 | 6.4 |
| reno-8-6 | nfsqo | 15.5 | 4.1 |  |  |  | 6.3 | 2.7 | 2.4 |
| ack-10-10 | old-smt | 192.4 | 37.8 | 51.5 | 1.8 | 9.2 |  | 16.6 | 48.0 |
| ack-10-10 | nfsq | 59.4 | 4.8 |  |  |  | 6.2 | 2.4 | 44.1 |
| ack-10-10 | nfsqo | 25.7 | 3.8 |  |  |  | 6.5 | 1.8 | 13.1 |
| allocation-8-8 | old-smt | 190.6 | 41.1 | 49.5 | 1.8 | 9.4 |  | 12.6 | 44.1 |
| allocation-8-8 | nfsq | 33.0 | 4.4 |  |  |  | 6.3 | 2.0 | 19.1 |
| allocation-8-8 | nfsqo | 22.3 | 4.2 |  |  |  | 6.5 | 1.6 | 9.6 |
| queue-8-10 | old-smt | 149.3 | 39.1 | 53.8 | 1.8 | 8.9 |  | 11.6 | 14.6 |
| queue-8-10 | nfsq | 14.3 | 3.8 |  |  |  | 5.9 | 3.0 | 1.6 |
| queue-8-10 | nfsqo | 13.1 | 3.4 |  |  |  | 6.2 | 2.9 | 0.4 |
| monitor-6-12 | old-smt | 165.9 | 36.4 | 52.3 | 1.9 | 10.5 |  | 36.5 | 8.2 |
| monitor-6-12 | nfsq | 21.8 | 3.9 |  |  |  | 6.3 | 3.5 | 7.9 |
| monitor-6-12 | nfsqo | 16.1 | 3.8 |  |  |  | 6.4 | 3.2 | 2.0 |
| lock-16-16 | old-smt | 316.9 | 45.1 | 51.8 | 1.8 | 9.0 |  | 23.4 | 140.2 |
| lock-16-16 | nfsq | 128.3 | 4.1 |  |  |  | 6.5 | 3.4 | 111.6 |
| lock-16-16 | nfsqo | 67.1 | 5.0 |  |  |  | 6.3 | 2.2 | 49.9 |
| raft-512-6 | old-smt | 134.1 | 38.2 | 51.5 | 0.0 | 8.9 |  | 5.3 | 15.9 |
| raft-512-6 | nfsq | 24.9 | 4.4 |  |  |  | 6.1 | 1.8 | 11.8 |
| raft-512-6 | nfsqo | 16.2 | 3.8 |  |  |  | 6.5 | 1.5 | 4.2 |
| reno-512-6 | old-smt | 219.6 | 38.2 | 46.2 | 0.0 | 9.1 |  | 11.0 | 79.0 |
| reno-512-6 | nfsq | 41.5 | 4.3 |  |  |  | 6.4 | 3.4 | 26.3 |
| reno-512-6 | nfsqo | 30.5 | 4.1 |  |  |  | 6.4 | 2.9 | 16.3 |
| allocation-12-12 | old-smt | 246.4 | 40.8 | 53.6 | 1.8 | 9.5 |  | 18.5 | 72.7 |
| allocation-12-12 | nfsq | 219.8 | 5.0 |  |  |  | 6.4 | 3.4 | 201.2 |
| allocation-12-12 | nfsqo | 39.3 | 5.1 |  |  |  | 6.4 | 2.2 | 24.2 |
| reno-4096-6 | old-smt | 239.0 | 42.6 | 53.9 | 0.0 | 9.5 |  | 12.3 | 78.2 |
| reno-4096-6 | nfsq | 129.6 | 4.7 |  |  |  | 6.4 | 3.7 | 113.7 |
| reno-4096-6 | nfsqo | 66.1 | 4.9 |  |  |  | 6.6 | 3.1 | 50.6 |

### Speedup of unroll+solve from switching one option on, geometric mean over the other options
| option | all | ack-10-10 | allocation-8-8 | queue-8-10 | monitor-6-12 | lock-16-16 | raft-512-6 | reno-512-6 | allocation-12-12 | reno-4096-6 |
|---|---|---|---|---|---|---|---|---|---|---|
| narrow width | 2.18x | 3.21x | 3.29x | 1.73x | 1.58x | 2.03x | 2.13x | 2.78x | 2.72x | 1.18x |
| functional unrolling | 1.45x | 0.75x | 1.21x | 5.96x | 2.13x | 1.09x | 1.10x | 1.40x | 1.22x | 1.23x |
| simplify | 1.00x | 0.99x | 1.12x | 0.92x | 0.90x | 0.96x | 0.97x | 1.08x | 1.15x | 1.00x |
| QF_BV solver | 2.02x | 2.04x | 4.04x | 2.33x | 1.42x | 1.70x | 1.35x | 1.48x | 4.78x | 1.24x |
| one query for all depths | 0.92x | 0.85x | 0.69x | 1.00x | 1.72x | 0.46x | 1.07x | 1.23x | 0.57x | 1.31x |

### Unroll+solve ms by encoding (six best by geometric mean, then references)
| encoding | mean | ack-10-10 | allocation-8-8 | queue-8-10 | monitor-6-12 | lock-16-16 | raft-512-6 | reno-512-6 | allocation-12-12 | reno-4096-6 |
|---|---|---|---|---|---|---|---|---|---|---|
| `nfqo` | 14.0 | 18.1 | 15.6 | 3.1 | 3.8 | 47.0 | 5.2 | 17.0 | 27.1 | 55.7 |
| `nfsqo` | 14.3 | 14.7 | 11.2 | 3.8 | 5.2 | 59.2 | 5.8 | 16.8 | 24.5 | 54.6 |
| `nqo` | 20.1 | 15.8 | 18.8 | 6.8 | 6.2 | 62.0 | 9.8 | 22.7 | 52.6 | 59.4 |
| `nf` | 22.9 | 21.9 | 20.3 | 3.7 | 7.1 | 53.2 | 12.7 | 31.4 | 86.0 | 79.3 |
| `nsq` | 23.1 | 13.9 | 21.4 | 14.3 | 8.7 | 37.0 | 7.5 | 34.2 | 51.6 | 105.4 |
| `fqo` | 23.3 | 25.5 | 21.6 | 4.2 | 4.9 | 109.7 | 11.7 | 42.8 | 64.8 | 51.8 |
| `nfsq` | 34.7 | 47.2 | 21.5 | 4.7 | 12.2 | 117.7 | 13.3 | 27.7 | 218.7 | 131.1 |
| `-` | 86.5 | 57.3 | 156.5 | 60.9 | 35.2 | 82.6 | 24.9 | 94.0 | 388.8 | 188.0 |
| `qp` | 47.4 | 43.9 | 39.6 | 17.2 | 16.4 | 76.7 | 23.4 | 133.4 | 95.3 | 108.3 |
| `fsqp` | 129.1 | 165.9 | 334.1 | 6.6 | 21.1 | 714.3 | 25.4 | 117.1 | 3494.7 | 174.9 |
| `nfsqp` | 74.3 | 63.0 | 225.2 | 4.8 | 11.5 | 437.7 | 8.0 | 39.8 | 3362.0 | 190.3 |

### Same SMT-LIB file, one query, ms (parse / solve, process start excluded)
| case and encoding | z3 | bitwuzla |
|---|---|---|
| ack-10-10 nfs | 8.6 / 17.0 | 1.2 / 9.7 |
| ack-10-10 f | 8.5 / 25.7 | 1.3 / 18.4 |
| allocation-8-8 nfs | 7.8 / 17.0 | 0.6 / 6.3 |
| allocation-8-8 f | 8.3 / 25.0 | 1.0 / 20.3 |
| queue-8-10 nfs | 7.8 / 0.2 | 0.5 / 0.1 |
| queue-8-10 f | 8.2 / 3.6 | 1.1 / 7.7 |
| monitor-6-12 nfs | 9.0 / 8.3 | 2.0 / 13.4 |
| monitor-6-12 f | 9.8 / 10.0 | 1.9 / 13.9 |
| lock-16-16 nfs | 8.0 / 65.4 | 1.3 / 41.7 |
| lock-16-16 f | 8.8 / 60.9 | 1.7 / 83.7 |
| raft-512-6 nfs | 7.9 / 8.5 | 0.6 / 3.3 |
| raft-512-6 f | 7.9 / 16.0 | 0.7 / 6.2 |
| reno-512-6 nfs | 8.5 / 23.3 | 1.1 / 13.2 |
| reno-512-6 f | 8.2 / 47.0 | 0.9 / 76.0 |
| allocation-12-12 nfs | 8.4 / 32.4 | 0.8 / 51.2 |
| allocation-12-12 f | 7.9 / 46.3 | 1.3 / 69.8 |
| reno-4096-6 nfs | 8.3 / 58.4 | 1.0 / 14.2 |
| reno-4096-6 f | 8.1 / 50.3 | 0.9 / 58.9 |

### Callgrind, millions of guest instructions
| case | noop | context | bfs | smt | smt-best |
|---|---|---|---|---|---|
| start | 3.3 | 8.3 |  |  |  |
| ack-12-12 |  |  | 56.5 | 733.4 | 151.6 |
| allocation-7-7 |  |  | 15.4 | 87.4 | 73.2 |
| queue-7-9 |  |  | 51.6 | 32.7 | 27.3 |
| raft-256-6 |  |  | 13.9 | 71.8 | 38.5 |
| reno-256-6 |  |  | 30.0 | 166.2 | 108.8 |
<!-- /results -->
