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

## Conclusions to recheck

Drafted from `--quick` runs on a busy machine, so these are hypotheses until the full run.
Each one is a row of the table "Do the conclusions above still hold?", computed from
the CSV files. Read them only together with that table.

1. With a free core, racing at once minimizes wall time. No planner is needed.
2. **Open:** does extrapolating BFS beat one constant delay learned on the other models?
   The two rows on this flipped between quick runs (ratios from 0.97 to 1.11), and so did
   the row comparing the learned delay with 25 ms. If the two ratios are under
   1.05 in the full run, a constant is enough. If not, extrapolation earns its place.
3. A constant is also a better SMT time estimate for an unseen model than a fit on
   width and depth. SMT times span a much narrower range than BFS times (last table),
   so an exact estimate should rarely change the decision.
4. Pausing BFS while SMT runs costs less CPU than racing.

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

**A bug in `../native`.** If BFS wins while Z3 is finishing a check that answers Sat,
the interrupt makes the model unreadable, `smt()` panics, and the watcher in `race.rs` then loops
forever. It needs a violating model and a close finish. Tests here hit it reliably before the fix, which is
the added arm `Sat if stopped()`, plus ending the watcher on unwinding. The code in `../native` is unchanged.

## Results

<!-- results -->
**Provisional: `--quick` cells only, on a busy machine. A full run replaces this.**

### Simulated regret against the oracle, 7 cells, 4 models
| policy | BFS while SMT runs | fitted | wall, mean | wall, worst | CPU, mean | CPU, worst | 1-core wall, mean | 1-core wall, worst | sum of wall ms | sum of CPU ms |
|---|---|---|---|---|---|---|---|---|---|---|
| BFS only |  |  | 1.51 | 6.01 | 1.51 | 6.01 | 1.51 | 6.01 | 220 | 220 |
| SMT only |  |  | 5.40 | 46.03 | 5.40 | 46.03 | 5.40 | 46.03 | 125 | 125 |
| immediate race | race |  | 1.02 | 1.11 | 5.70 | 23.06 | 1.82 | 2.11 | 73 | 174 |
| immediate race | pause |  | 5.57 | 46.50 | 5.57 | 46.50 | 5.57 | 46.50 | 129 | 129 |
| delay 25 ms | race |  | 1.28 | 3.04 | 1.42 | 4.04 | 1.41 | 4.04 | 123 | 165 |
| delay 25 ms | pause |  | 1.34 | 3.04 | 1.34 | 3.04 | 1.34 | 3.04 | 140 | 140 |
| best delay | race | hindsight: 3 / 3 ms | 1.07 | 1.31 | 1.34 | 2.31 | 1.34 | 2.31 | 82 | 142 |
| best delay | pause | hindsight: 3 / 3 ms | 1.09 | 1.31 | 1.09 | 1.31 | 1.09 | 1.31 | 85 | 85 |
| learned delay | race | LOMO | 1.21 | 3.41 | 1.45 | 4.41 | 1.45 | 4.41 | 108 | 169 |
| learned delay | pause | LOMO | 1.09 | 1.31 | 1.09 | 1.31 | 1.09 | 1.31 | 85 | 85 |
| ski, constant | race | LOMO | 1.22 | 2.58 | 1.40 | 3.58 | 1.40 | 3.58 | 109 | 157 |
| ski, constant | pause | LOMO | 1.29 | 2.58 | 1.29 | 2.58 | 1.29 | 2.58 | 126 | 126 |
| ski, width+depth | race | LOMO | 1.22 | 3.58 | 1.40 | 4.58 | 1.40 | 4.58 | 111 | 156 |
| ski, width+depth | pause | LOMO | 1.30 | 3.58 | 1.30 | 3.58 | 1.30 | 3.58 | 130 | 130 |
| ski, true SMT time | race | cheats | 1.19 | 2.04 | 1.32 | 3.04 | 1.32 | 3.04 | 103 | 138 |
| ski, true SMT time | pause | cheats | 1.19 | 2.04 | 1.19 | 2.04 | 1.19 | 2.04 | 103 | 103 |
| extrapolate, constant | race | LOMO | 1.03 | 1.17 | 1.58 | 4.24 | 1.39 | 2.18 | 75 | 147 |
| extrapolate, constant | pause | LOMO | 1.23 | 3.88 | 1.23 | 3.88 | 1.23 | 3.88 | 86 | 86 |
| guarded, constant | race | LOMO | 1.09 | 1.43 | 1.34 | 2.43 | 1.34 | 2.43 | 84 | 143 |
| guarded, constant | pause | LOMO | 1.11 | 1.43 | 1.11 | 1.43 | 1.11 | 1.43 | 88 | 88 |
| guarded, width+depth | race | LOMO | 1.08 | 1.68 | 1.34 | 2.68 | 1.34 | 2.68 | 81 | 140 |
| guarded, width+depth | pause | LOMO | 1.10 | 1.68 | 1.10 | 1.68 | 1.10 | 1.68 | 86 | 86 |
| extrapolate, true SMT time | race | cheats | 1.03 | 1.17 | 1.58 | 4.24 | 1.39 | 2.18 | 75 | 147 |
| extrapolate, true SMT time | pause | cheats | 1.23 | 3.88 | 1.23 | 3.88 | 1.23 | 3.88 | 86 | 86 |

### CPU regret per held-out model, racing (mean / worst cell)
| held-out model | cells | delay 25 ms | learned delay | ski, constant | ski, width+depth | guarded, constant | guarded, width+depth |
|---|---|---|---|---|---|---|---|
| allocation | 2 | 1.12 / 1.26 | 1.39 / 1.94 | 1.21 / 1.47 | 1.18 / 1.40 | 1.38 / 1.90 | 1.37 / 1.89 |
| queue | 2 | 2.01 / 4.04 | 2.10 / 4.41 | 1.89 / 3.58 | 2.14 / 4.58 | 1.56 / 2.43 | 1.64 / 2.68 |
| lock | 1 | 1.00 / 1.00 | 1.00 / 1.00 | 1.00 / 1.00 | 1.00 / 1.00 | 1.00 / 1.00 | 1.00 / 1.00 |
| raft | 2 | 1.80 / 3.23 | 1.51 / 2.28 | 1.69 / 2.87 | 1.52 / 2.30 | 1.52 / 2.30 | 1.44 / 2.06 |

### wall regret per held-out model, racing (mean / worst cell)
| held-out model | cells | delay 25 ms | learned delay | ski, constant | ski, width+depth | guarded, constant | guarded, width+depth |
|---|---|---|---|---|---|---|---|
| allocation | 2 | 1.02 / 1.04 | 1.02 / 1.04 | 1.02 / 1.04 | 1.02 / 1.04 | 1.02 / 1.04 | 1.02 / 1.04 |
| queue | 2 | 1.74 / 3.04 | 1.85 / 3.41 | 1.61 / 2.58 | 1.89 / 3.58 | 1.20 / 1.43 | 1.29 / 1.68 |
| lock | 1 | 1.00 / 1.00 | 1.00 / 1.00 | 1.00 / 1.00 | 1.00 / 1.00 | 1.00 / 1.00 | 1.00 / 1.00 |
| raft | 2 | 1.49 / 2.23 | 1.13 / 1.28 | 1.37 / 1.87 | 1.14 / 1.30 | 1.14 / 1.30 | 1.03 / 1.06 |

### Error of SMT time estimates, as a factor (SMT time itself spans 11.1 to 31.5 ms)
| estimate | mean | worst | worst cell |
|---|---|---|---|
| constant, LOMO | 1.43 | 1.95 | allocation-9-9 |
| width, depth, LOMO | 1.91 | 4.12 | raft-2048-6 |
| term nodes, LOMO | 1.78 | 4.33 | queue-6-8 |
| per-depth times of `nfsq`, seen to half depth | 1.27 | 2.62 | allocation-5-5 |

### Predicting the remaining BFS time, for cells whose BFS runs at least twice as long as the observation
| observed ms | cells | extrapolation: mean factor | worst | "as long again": mean factor | worst | extrapolation picks the right side of SMT time | "as long again" does |
|---|---|---|---|---|---|---|---|
| 2 | 3 | 3.77 | 18.20 | 16.87 | 53.30 | 67% | 33% |
| 5 | 3 | 2.32 | 5.15 | 8.36 | 22.21 | 67% | 33% |
| 10 | 3 | 2.14 | 6.10 | 4.41 | 11.93 | 89% | 33% |
| 20 | 2 | 1.23 | 1.65 | 2.88 | 5.56 | 100% | 83% |

### Live scheduler over simulator, ratio of medians
| rule | BFS while SMT runs | cores | cells | wall: mean | min | max | CPU: mean | min | max |
|---|---|---|---|---|---|---|---|---|---|
| delay:0 | race | all | 2 | 1.17 | 1.07 | 1.27 | 1.07 | 1.02 | 1.12 |
| delay:0 | race | one | 2 | 1.06 | 0.98 | 1.14 | 0.92 | 0.89 | 0.95 |
| delay:0 | pause | all | 2 | 1.05 | 1.05 | 1.05 | 1.08 | 1.07 | 1.08 |
| delay:0 | pause | one | 2 | 1.11 | 1.07 | 1.15 | 1.08 | 1.07 | 1.09 |
| delay:25 | race | all | 2 | 1.04 | 1.01 | 1.06 | 0.99 | 0.87 | 1.12 |
| delay:25 | race | one | 2 | 1.02 | 0.97 | 1.08 | 0.98 | 0.96 | 1.00 |
| delay:25 | pause | all | 2 | 1.06 | 0.93 | 1.20 | 1.10 | 0.93 | 1.31 |
| delay:25 | pause | one | 2 | 0.90 | 0.73 | 1.10 | 0.86 | 0.71 | 1.05 |
| cost | race | all | 2 | 1.16 | 1.16 | 1.16 | 1.11 | 1.10 | 1.11 |
| cost | race | one | 2 | 1.24 | 1.11 | 1.39 | 1.17 | 1.03 | 1.32 |
| cost | pause | all | 2 | 1.05 | 0.94 | 1.18 | 1.07 | 0.96 | 1.18 |
| cost | pause | one | 2 | 1.17 | 1.11 | 1.24 | 1.09 | 1.04 | 1.15 |

### Probed BFS over plain BFS
| measure | cells | mean | worst |
|---|---|---|---|
| wall, cells over 10 ms | 3 | 1.00 | 1.11 |
| instructions, raft-256-6 | 1 | 1.00 | 1.00 |

### Do the conclusions above still hold?
| claim (left < right) | left | right | holds |
|---|---|---|---|
| immediate race has lower mean wall regret than a 25 ms delay | 1.02 | 1.28 | yes |
| a 25 ms delay has lower mean CPU regret than an immediate race | 1.42 | 5.70 | yes |
| learned delay over guarded extrapolation (constant estimate), mean CPU regret, is under 1.05 | 1.08 | 1.05 | **NO** |
| the same for mean wall regret | 1.11 | 1.05 | **NO** |
| learned delay has lower mean CPU regret than the 25 ms delay | 1.45 | 1.42 | **NO** |
| a constant SMT estimate has a lower mean error than the width+depth fit | 1.43 | 1.91 | yes |
| pausing BFS lowers mean CPU regret of the learned delay | 1.09 | 1.45 | yes |
| simulated costs above the proved bound, out of 226 | 0 | 1 | yes |
| live and simulated medians differ by a mean factor under 1.25 | 1.12 | 1.25 | yes |

### Cells, median ms inside the process
| model-size-depth | states | transitions, at least | BFS | SMT `nfsqo` | SMT `nfsq` | of which deepest third of depths | width | term nodes |
|---|---|---|---|---|---|---|---|---|
| allocation-5-5 | 243 | 0 | 0.81 | 13.78 | 18.39 | 26% | 5 | 175 |
| allocation-9-9 | 19683 | 500299 | 30.62 | 31.46 | 118.49 | 69% | 9 | 320 |
| queue-6-8 | 4096 | 25773 | 3.25 | 11.14 | 13.56 | 16% | 12 | 36 |
| queue-8-10 | 65536 | 523016 | 56.55 | 12.59 | 16.64 | 17% | 16 | 44 |
| lock-8-8 | 9 | 0 | 0.49 | 22.76 | 20.11 | 30% | 8 | 194 |
| raft-256-6 | 253 | 30268 | 2.56 | 13.60 | 23.27 | 40% | 9 | 200 |
| raft-2048-6 | 2045 | 4067328 | 132.50 | 17.90 | 30.86 | 45% | 12 | 200 |
<!-- /results -->
