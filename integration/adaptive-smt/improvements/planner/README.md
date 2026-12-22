# When should SMT join a running BFS?

The race in `../native` gives BFS a fixed 25 ms head start. This experiment asks
whether watching BFS and knowing the bound allows a better decision.

```sh
. <venv with extraction/requirements.txt>/bin/activate
python3 integration/adaptive-smt/improvements/planner/run.py          # tests, sweep, simulation, live runs
python3 integration/adaptive-smt/improvements/planner/run.py --quick  # tests and 7 cells
python3 integration/adaptive-smt/improvements/planner/run.py --report # tables from results/*.csv
```

A full run rewrites `results/*.csv` and everything between the result markers below.

## Conclusions

Each is a row of the table "Do the conclusions above still hold?", computed from the CSV files.
Two draft conclusions did not survive the full run and are corrected here.

1. **With a free core, race at once.** It minimizes wall time (mean regret 1.00) and needs no planner. The
   price is CPU: 4.5 times the oracle's on average, because small cases pay for starting Z3.
2. **When CPU matters, watching BFS helps a little.** Guarded extrapolation has a mean CPU regret of 1.39,
   against 1.47 for one constant delay learned on the other models and 1.51 for the fixed 25 ms. The worst
   cell improves more: 2.6 against 3.1 and 4.6. The draft expected a constant to be just as good.
3. **A better SMT time estimate is not worth having.** A constant is about as accurate as a fit on width and
   depth (mean error 1.74 against 1.72, with a better worst case), and even the true SMT time barely improves
   the extrapolating rules.
4. **Pausing BFS while SMT runs costs less CPU than racing** for every delayed rule.
5. **Extrapolation predicts the decision, not the time.** After 5 ms it picks the right side of the SMT time in 88% of
   the cells still running, while its estimate of the remaining time can be wrong by many orders of magnitude.

This is weak evidence. There are seven models, five of them toys, and the cells of
one model are not independent. Means depend on which sizes were put in the sweep.
All sweep cells are safe; violating models are used only for correctness tests. The encoding
`nfsqo` was chosen in `../native` on mostly the same cells.

## What is here

* `src/probe.rs`: the BFS of `../native` plus samples of time, states, transitions and
  expanded states, exact layer sizes, a pause switch and a state cap.
* `src/plan.rs`: the rules, the extrapolation, and the live scheduler.
* `src/smt.rs`: copy of `../native/src/smt.rs` with one added match arm (see below).
  `models.rs` and `bfs.rs` are included from `../native` by path.
* `run.py`: measurement, least-squares fits, simulator and tables.

The simulator asks the Rust binary (`planner offline`) when a rule fires on a recorded
series. So live and simulated decisions come from the same code.

**Layers.** With one thread Stateright's queue is first in, first out. A layer is
complete when as many states have been expanded as were known when the layer began.
Reading the state count at that moment gives exact layer sizes with one comparison per
expanded state. Polling alone missed the early layers.

**Extrapolation.** The current layer's rest, then one layer after another up to the
bound, each `growth` times the last. Growth is new states per expansion. If it fell
since the previous layer it keeps falling by that ratio. Work is priced at recent time per
expansion, which contains branching and duplicates. That covers Raft, where
few states have thousands of successors each. Nothing in it is fitted.

## Policies and costs

`B` and `S` are the times BFS and SMT need alone, `t` is when SMT starts.

| | BFS done by `t` | race | pause BFS |
|---|---|---|---|
| wall, a core for each engine | B | min(B, t+S) | t+S |
| CPU | B | t + min(B-t, S) + SMT's CPU until it stops | t+S |
| wall, one shared core | B | t + 2 min(B-t, S) | t+S |

SMT stops when BFS finishes, but not before context creation and unrolling are over,
which Z3 cannot interrupt. The oracle runs only the faster engine, so it costs min(B, S)
in all three. Process start is excluded. Memory interference and BFS stopping time are ignored.
The live table shows what that leaves out.

* **ski**: start when BFS has run as long as the SMT estimate.
* **extrapolate**: start when the predicted rest of BFS exceeds the SMT estimate.
* **guarded**: the same, but not before 0.25 and at the latest at 4 times the estimate.
  0.25 was fixed beforehand.
* **LOMO** (leave one model out): the parameter was fitted on the other models. "cheats"
  uses the true SMT time and bounds what a better estimate could give.
* The delay is fitted to mean CPU regret, because wall time alone always prefers 0.

## Worst case

Assume SMT is conclusive after S, SMT starts at t > 0 unless BFS finished first, and the
costs above. Let m = min(t, S).

* If B <= t the cost is B and the ratio to min(B, S) is at most max(1, t/S).
* If B > t, the oracle pays at least m. Wall time (either variant) and CPU when pausing are at
  most t+S, so the ratio is at most (t+S)/m = 1 + max(t/S, S/t). Racing uses at
  most t+2S of CPU or shared-core wall time, so (t+2S)/m.

At t = S this gives **2 for wall time and for pausing, 3 for racing CPU**. 2 is the known
optimum for deterministic ski rental. If the estimate is off by a factor e, the first bound becomes
1+e. A fixed delay is ski rental with a constant estimate, so its bound depends only on
how far SMT times spread around it. The guarded rule starts between E/4 and 4E for estimate E, so
it has the bound 1+4e. Unguarded extrapolation has none, since one wrong prediction at 1 ms
can cost S/t. Neither does an immediate race for CPU, but its wall ratio is 1.
Sampling adds up to 1 ms or 1/32 to t. `run.py` checks simulated costs against these bounds.

If SMT gives up after T instead, pausing costs up to B+T and racing up to B wall and
B+T CPU, so no bound against BFS exists unless T is limited.

## Verdicts and checks

`PASS bounded=D` covers every sequence of at most D actions with payloads below the size
argument. `unbounded` means BFS exhausted the reachable states. SMT is only ever bounded.
The scheduler returns `UNKNOWN` if neither engine is conclusive. If SMT gives up, a paused BFS resumes.
If BFS hits its state cap, SMT starts under every rule.

`cargo test` (run by `run.py`) covers:

* For all models and mutants at every bound up to 5 (3 for Raft and Reno), the probed BFS equals the one
  in `../native` in verdict and state count, and every rule agrees, racing and pausing.
  Every mutant is caught and its witness replayed natively.
* 1 ms SMT timeouts, a 500-state cap, and both together, for every rule: the other
  engine decides, or the answer is `UNKNOWN`. With a mutant it is never safe.
* Pausing or cancelling BFS at 40 moments, on a safe and a violating model.
* Exact layer sizes against separate runs, and the extrapolation on synthetic series.

**A bug this found in `../native`.** If BFS won while Z3 was finishing a check that answered Sat,
the interrupt made the model unreadable, `smt()` panicked, and the watcher in `race.rs` looped
forever. It needed a violating model and a close finish (about 1 run in 300 there). Both copies now have
the arm `Sat if stopped()` and end the watcher on unwinding.

## Results

<!-- results -->
### Simulated regret against the oracle, 62 cells, 7 models
| policy | BFS while SMT runs | fitted | wall, mean | wall, worst | CPU, mean | CPU, worst | 1-core wall, mean | 1-core wall, worst | sum of wall ms | sum of CPU ms |
|---|---|---|---|---|---|---|---|---|---|---|
| BFS only |  |  | 2.20 | 81.29 | 2.20 | 81.29 | 2.20 | 81.29 | 9190 | 9190 |
| SMT only |  |  | 4.33 | 84.15 | 4.33 | 84.15 | 4.33 | 84.15 | 1448 | 1448 |
| immediate race | race |  | 1.00 | 1.03 | 4.51 | 16.66 | 1.87 | 2.03 | 859 | 1956 |
| immediate race | pause |  | 4.39 | 84.45 | 4.39 | 84.45 | 4.39 | 84.45 | 1463 | 1463 |
| delay 25 ms | race |  | 1.32 | 3.59 | 1.51 | 4.59 | 1.50 | 4.59 | 1425 | 2076 |
| delay 25 ms | pause |  | 1.34 | 3.59 | 1.34 | 3.59 | 1.34 | 3.59 | 1485 | 1485 |
| best delay | race | hindsight: 10 / 5 ms | 1.17 | 2.07 | 1.45 | 3.07 | 1.44 | 3.07 | 1103 | 1838 |
| best delay | pause | hindsight: 10 / 5 ms | 1.21 | 4.14 | 1.21 | 4.14 | 1.21 | 4.14 | 1149 | 1149 |
| learned delay | race | LOMO | 1.16 | 2.07 | 1.47 | 3.07 | 1.44 | 3.07 | 1085 | 1841 |
| learned delay | pause | LOMO | 1.27 | 6.18 | 1.27 | 6.18 | 1.27 | 6.18 | 1185 | 1185 |
| ski, constant | race | LOMO | 1.27 | 3.18 | 1.49 | 4.18 | 1.48 | 4.18 | 1315 | 1995 |
| ski, constant | pause | LOMO | 1.32 | 3.18 | 1.32 | 3.18 | 1.32 | 3.18 | 1401 | 1401 |
| ski, width+depth | race | LOMO | 1.31 | 3.87 | 1.51 | 4.87 | 1.50 | 4.87 | 1400 | 2066 |
| ski, width+depth | pause | LOMO | 1.35 | 3.87 | 1.35 | 3.87 | 1.35 | 3.87 | 1488 | 1488 |
| ski, true SMT time | race | cheats | 1.28 | 2.11 | 1.49 | 3.11 | 1.48 | 3.11 | 1501 | 2155 |
| ski, true SMT time | pause | cheats | 1.31 | 2.11 | 1.31 | 2.11 | 1.31 | 2.11 | 1541 | 1541 |
| extrapolate, constant | race | LOMO | 1.03 | 1.69 | 1.44 | 2.95 | 1.40 | 2.14 | 895 | 1690 |
| extrapolate, constant | pause | LOMO | 1.13 | 3.73 | 1.13 | 3.73 | 1.13 | 3.73 | 1001 | 1001 |
| guarded, constant | race | LOMO | 1.11 | 1.88 | 1.39 | 2.60 | 1.39 | 2.60 | 995 | 1719 |
| guarded, constant | pause | LOMO | 1.14 | 2.39 | 1.14 | 2.39 | 1.14 | 2.39 | 1062 | 1062 |
| guarded, width+depth | race | LOMO | 1.12 | 1.88 | 1.39 | 2.75 | 1.39 | 2.75 | 1016 | 1733 |
| guarded, width+depth | pause | LOMO | 1.16 | 2.54 | 1.16 | 2.54 | 1.16 | 2.54 | 1091 | 1091 |
| extrapolate, true SMT time | race | cheats | 1.03 | 1.14 | 1.44 | 2.95 | 1.40 | 2.14 | 888 | 1693 |
| extrapolate, true SMT time | pause | cheats | 1.12 | 3.73 | 1.12 | 3.73 | 1.12 | 3.73 | 994 | 994 |

### CPU regret per held-out model, racing (mean / worst cell)
| held-out model | cells | delay 25 ms | learned delay | ski, constant | ski, width+depth | guarded, constant | guarded, width+depth |
|---|---|---|---|---|---|---|---|
| ack | 11 | 1.46 / 3.00 | 1.49 / 2.41 | 1.47 / 2.73 | 1.47 / 2.90 | 1.50 / 2.20 | 1.48 / 2.23 |
| allocation | 12 | 1.43 / 2.98 | 1.52 / 2.23 | 1.41 / 2.77 | 1.43 / 2.74 | 1.37 / 2.22 | 1.37 / 2.18 |
| queue | 9 | 1.48 / 4.06 | 1.46 / 2.85 | 1.48 / 3.79 | 1.53 / 4.87 | 1.34 / 2.48 | 1.35 / 2.75 |
| monitor | 8 | 2.08 / 4.35 | 1.85 / 2.95 | 2.06 / 3.96 | 2.25 / 4.66 | 1.70 / 2.54 | 1.73 / 2.68 |
| lock | 4 | 1.00 / 1.00 | 1.00 / 1.00 | 1.00 / 1.00 | 1.00 / 1.00 | 1.00 / 1.00 | 1.00 / 1.00 |
| raft | 9 | 1.77 / 4.59 | 1.58 / 3.07 | 1.72 / 4.18 | 1.66 / 3.51 | 1.48 / 2.60 | 1.47 / 2.42 |
| reno | 9 | 1.54 / 2.96 | 1.52 / 2.40 | 1.51 / 2.72 | 1.52 / 2.36 | 1.43 / 2.18 | 1.47 / 2.09 |

### wall regret per held-out model, racing (mean / worst cell)
| held-out model | cells | delay 25 ms | learned delay | ski, constant | ski, width+depth | guarded, constant | guarded, width+depth |
|---|---|---|---|---|---|---|---|
| ack | 11 | 1.19 / 2.00 | 1.09 / 1.41 | 1.15 / 1.73 | 1.20 / 1.90 | 1.04 / 1.20 | 1.06 / 1.23 |
| allocation | 12 | 1.22 / 1.98 | 1.06 / 1.23 | 1.18 / 1.77 | 1.20 / 1.74 | 1.06 / 1.22 | 1.06 / 1.18 |
| queue | 9 | 1.39 / 3.06 | 1.24 / 1.85 | 1.36 / 2.78 | 1.45 / 3.87 | 1.18 / 1.88 | 1.22 / 1.88 |
| monitor | 8 | 1.76 / 3.35 | 1.39 / 1.95 | 1.67 / 2.96 | 1.98 / 3.65 | 1.25 / 1.53 | 1.36 / 1.68 |
| lock | 4 | 1.00 / 1.00 | 1.00 / 1.00 | 1.00 / 1.00 | 1.00 / 1.00 | 1.00 / 1.00 | 1.00 / 1.00 |
| raft | 9 | 1.55 / 3.59 | 1.30 / 2.07 | 1.49 / 3.18 | 1.43 / 2.51 | 1.19 / 1.60 | 1.15 / 1.42 |
| reno | 9 | 1.24 / 1.96 | 1.11 / 1.40 | 1.19 / 1.71 | 1.11 / 1.36 | 1.05 / 1.18 | 1.03 / 1.09 |

### Error of SMT time estimates, as a factor (SMT time itself spans 9.5 to 71.1 ms)
| estimate | mean | worst | worst cell |
|---|---|---|---|
| constant, LOMO | 1.74 | 3.90 | lock-16-16 |
| width, depth, LOMO | 1.72 | 5.46 | reno-4096-2 |
| term nodes, LOMO | 1.65 | 2.98 | queue-3-5 |
| per-depth times of `nfsq`, seen to half depth | 1.81 | 145.01 | reno-4096-6 |

### Predicting the remaining BFS time, for cells whose BFS runs at least twice as long as the observation
| observed ms | cells | extrapolation: mean factor | worst | "as long again": mean factor | worst | extrapolation picks the right side of SMT time | "as long again" does |
|---|---|---|---|---|---|---|---|
| 2 | 36 | 33.16 | 89556834740.13 | 27.87 | 757.07 | 85% | 30% |
| 5 | 31 | 13.28 | 41691945.98 | 19.86 | 321.69 | 88% | 17% |
| 10 | 27 | 7.56 | 813604.38 | 13.34 | 182.51 | 89% | 18% |
| 20 | 22 | 6.58 | 59642.59 | 9.87 | 91.11 | 99% | 44% |

### Live scheduler over simulator, ratio of medians
| rule | BFS while SMT runs | cores | cells | wall: mean | min | max | CPU: mean | min | max |
|---|---|---|---|---|---|---|---|---|---|
| delay:0 | race | all | 8 | 1.10 | 0.95 | 1.28 | 1.07 | 0.76 | 1.23 |
| delay:0 | race | one | 8 | 1.21 | 0.97 | 2.51 | 1.08 | 0.88 | 1.26 |
| delay:0 | pause | all | 8 | 1.05 | 0.88 | 1.25 | 1.08 | 0.90 | 1.34 |
| delay:0 | pause | one | 8 | 1.07 | 0.94 | 1.23 | 1.06 | 0.90 | 1.22 |
| delay:25 | race | all | 8 | 0.99 | 0.92 | 1.10 | 1.10 | 0.86 | 1.85 |
| delay:25 | race | one | 8 | 0.94 | 0.57 | 1.21 | 0.96 | 0.60 | 1.21 |
| delay:25 | pause | all | 8 | 1.03 | 0.92 | 1.12 | 1.13 | 0.97 | 1.42 |
| delay:25 | pause | one | 8 | 0.98 | 0.54 | 1.16 | 0.99 | 0.56 | 1.14 |
| cost | race | all | 8 | 1.04 | 0.89 | 1.12 | 1.21 | 0.90 | 1.99 |
| cost | race | one | 8 | 0.99 | 0.47 | 1.28 | 1.01 | 0.49 | 1.28 |
| cost | pause | all | 8 | 1.03 | 0.92 | 1.17 | 1.12 | 1.00 | 1.55 |
| cost | pause | one | 8 | 0.96 | 0.41 | 1.28 | 0.97 | 0.43 | 1.28 |

### Probed BFS over plain BFS
| measure | cells | mean | worst |
|---|---|---|---|
| wall, cells over 10 ms | 28 | 1.00 | 1.24 |
| instructions, allocation-8-8 | 1 | 1.01 | 1.01 |
| instructions, raft-256-6 | 1 | 1.00 | 1.00 |

### Do the conclusions above still hold?
| claim (left < right) | left | right | holds |
|---|---|---|---|
| immediate race has lower mean wall regret than a 25 ms delay | 1.00 | 1.32 | yes |
| a 25 ms delay has lower mean CPU regret than an immediate race | 1.51 | 4.51 | yes |
| learned delay over guarded extrapolation (constant estimate), mean CPU regret, is under 1.05 | 1.06 | 1.05 | **NO** |
| the same for mean wall regret | 1.05 | 1.05 | yes |
| learned delay has lower mean CPU regret than the 25 ms delay | 1.47 | 1.51 | yes |
| a constant SMT estimate has a lower mean error than the width+depth fit | 1.74 | 1.72 | **NO** |
| pausing BFS lowers mean CPU regret of the learned delay | 1.27 | 1.47 | yes |
| simulated costs above the proved bound, out of 3406 | 0 | 1 | yes |
| live and simulated medians differ by a mean factor under 1.25 | 1.14 | 1.25 | yes |

### Cells, median ms inside the process
| model-size-depth | states | transitions, at least | BFS | SMT `nfsqo` | SMT `nfsq` | of which deepest third of depths | width | term nodes |
|---|---|---|---|---|---|---|---|---|
| ack-4-4 | 31 | 0 | 0.63 | 10.42 | 13.25 | 14% | 4 | 122 |
| ack-6-6 | 127 | 0 | 0.83 | 14.65 | 16.26 | 25% | 6 | 206 |
| ack-8-8 | 511 | 0 | 1.06 | 16.50 | 34.29 | 58% | 8 | 263 |
| ack-10-10 | 2047 | 20120 | 2.86 | 27.94 | 69.94 | 63% | 10 | 354 |
| ack-12-12 | 8191 | 188071 | 9.99 | 35.99 | 146.87 | 76% | 12 | 428 |
| ack-13-13 | 16383 | 399526 | 18.54 | 40.98 | 192.76 | 65% | 13 | 465 |
| ack-14-14 | 32767 | 892836 | 40.74 | 53.27 | 223.64 | 70% | 14 | 502 |
| ack-15-15 | 65535 | 1904420 | 96.01 | 47.01 | 255.33 | 70% | 15 | 539 |
| ack-16-16 | 131071 | 4132539 | 222.85 | 62.59 | 459.81 | 72% | 16 | 543 |
| ack-16-8 | 65536 | 1319232 | 70.11 | 24.53 | 67.28 | 74% | 16 | 263 |
| ack-16-12 | 127858 | 3835009 | 197.97 | 44.82 | 144.56 | 56% | 16 | 403 |
| allocation-3-3 | 27 | 0 | 0.64 | 9.70 | 10.40 | 11% | 3 | 103 |
| allocation-4-4 | 81 | 0 | 0.68 | 10.53 | 11.66 | 13% | 4 | 130 |
| allocation-5-5 | 243 | 0 | 0.89 | 12.20 | 13.75 | 22% | 5 | 175 |
| allocation-6-6 | 729 | 0 | 1.23 | 14.86 | 26.03 | 55% | 6 | 212 |
| allocation-7-7 | 2187 | 40412 | 3.15 | 19.37 | 24.57 | 37% | 7 | 248 |
| allocation-8-8 | 6561 | 150649 | 8.15 | 20.16 | 30.60 | 45% | 8 | 267 |
| allocation-9-9 | 19683 | 504909 | 25.88 | 24.70 | 106.51 | 67% | 9 | 320 |
| allocation-10-10 | 59049 | 1718677 | 89.31 | 35.67 | 111.97 | 44% | 10 | 356 |
| allocation-11-11 | 177147 | 5692230 | 402.06 | 32.71 | 207.47 | 71% | 11 | 392 |
| allocation-12-12 | 531441 | 18778247 | 1715.40 | 37.81 | 259.51 | 48% | 12 | 428 |
| allocation-10-5 | 12585 | 131620 | 9.12 | 21.94 | 19.16 | 31% | 10 | 176 |
| allocation-12-6 | 94449 | 1271268 | 95.51 | 25.89 | 55.40 | 70% | 12 | 212 |
| queue-3-5 | 64 | 0 | 0.69 | 10.07 | 11.77 | 10% | 6 | 24 |
| queue-4-6 | 256 | 0 | 0.82 | 9.98 | 11.12 | 10% | 8 | 28 |
| queue-5-7 | 1024 | 0 | 1.09 | 11.16 | 11.30 | 10% | 10 | 32 |
| queue-6-8 | 4096 | 32768 | 3.04 | 11.14 | 11.89 | 15% | 12 | 36 |
| queue-7-9 | 16384 | 126145 | 9.15 | 11.44 | 12.94 | 15% | 14 | 40 |
| queue-8-10 | 65536 | 512921 | 54.17 | 12.94 | 13.01 | 14% | 16 | 44 |
| queue-9-11 | 262144 | 2038395 | 338.27 | 12.45 | 16.42 | 18% | 18 | 48 |
| queue-9-6 | 4096 | 8192 | 2.04 | 9.60 | 12.21 | 10% | 18 | 28 |
| queue-9-8 | 65536 | 131072 | 22.61 | 12.48 | 13.37 | 16% | 18 | 36 |
| monitor-3-6 | 448 | 0 | 0.85 | 10.95 | 13.40 | 15% | 6 | 116 |
| monitor-4-8 | 2048 | 7130 | 1.48 | 12.28 | 13.28 | 22% | 8 | 182 |
| monitor-5-10 | 9216 | 40730 | 5.52 | 11.95 | 18.13 | 27% | 10 | 263 |
| monitor-6-12 | 40960 | 222722 | 23.48 | 15.72 | 22.32 | 37% | 12 | 359 |
| monitor-7-14 | 180224 | 941281 | 152.42 | 18.32 | 33.40 | 46% | 14 | 470 |
| monitor-8-16 | 786432 | 4065535 | 1218.81 | 17.43 | 34.83 | 47% | 16 | 596 |
| monitor-8-8 | 589824 | 589824 | 214.83 | 11.20 | 13.82 | 25% | 16 | 166 |
| monitor-8-12 | 786432 | 4144350 | 1115.46 | 13.02 | 23.30 | 37% | 16 | 388 |
| lock-4-4 | 5 | 0 | 0.64 | 10.07 | 13.19 | 9% | 4 | 89 |
| lock-8-8 | 9 | 0 | 0.73 | 19.77 | 20.13 | 30% | 8 | 194 |
| lock-12-12 | 13 | 0 | 0.67 | 60.17 | 42.84 | 39% | 12 | 324 |
| lock-16-16 | 17 | 0 | 0.86 | 71.13 | 139.52 | 69% | 16 | 402 |
| raft-8-6 | 5 | 0 | 0.70 | 12.13 | 13.65 | 16% | 4 | 199 |
| raft-64-6 | 61 | 0 | 0.79 | 14.51 | 20.80 | 24% | 7 | 200 |
| raft-128-6 | 125 | 0 | 1.18 | 13.53 | 16.73 | 22% | 8 | 200 |
| raft-256-6 | 253 | 32625 | 2.37 | 17.16 | 21.20 | 39% | 9 | 200 |
| raft-512-6 | 509 | 254838 | 8.34 | 14.39 | 22.57 | 35% | 10 | 200 |
| raft-1024-6 | 1021 | 1045504 | 30.31 | 15.67 | 27.92 | 38% | 11 | 200 |
| raft-2048-6 | 2045 | 4146554 | 111.24 | 14.10 | 25.61 | 41% | 12 | 200 |
| raft-4096-6 | 4093 | 16373272 | 417.20 | 13.11 | 24.16 | 39% | 13 | 200 |
| raft-4096-2 | 4093 | 16504639 | 429.78 | 9.52 | 11.38 | 13% | 13 | 72 |
| reno-8-6 | 4 | 0 | 0.68 | 13.57 | 20.10 | 24% | 17 | 518 |
| reno-64-6 | 85 | 0 | 0.83 | 21.09 | 27.72 | 30% | 17 | 518 |
| reno-128-6 | 181 | 0 | 1.91 | 27.48 | 32.22 | 33% | 17 | 517 |
| reno-256-6 | 373 | 89374 | 4.99 | 26.20 | 43.02 | 37% | 17 | 518 |
| reno-512-6 | 757 | 361797 | 15.99 | 27.21 | 39.32 | 39% | 18 | 526 |
| reno-1024-6 | 1525 | 1549879 | 68.80 | 38.17 | 82.20 | 38% | 19 | 567 |
| reno-2048-6 | 3061 | 6087483 | 233.98 | 42.77 | 91.79 | 42% | 20 | 567 |
| reno-4096-6 | 6133 | 24513970 | 922.33 | 70.03 | 155.81 | 45% | 21 | 567 |
| reno-4096-2 | 6133 | 16404615 | 649.67 | 24.09 | 38.27 | 50% | 21 | 187 |
<!-- /results -->
