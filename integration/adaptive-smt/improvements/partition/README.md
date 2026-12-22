# Which variables should be explicit?

A system with n state variables has 2^n explicit/symbolic partitions. Fully explicit is ordinary breadth-first search (BFS). Fully symbolic is reachability over formulas. This experiment runs every partition of small models, then asks whether the best one can be found online.

```sh
python3 run.py            # tests, full sweep, online strategies, tables
python3 run.py --quick    # tests and five instances
python3 run.py --tables   # print the timing tables from the CSV files
python3 run.py --counts   # redo only the Callgrind counts
```

Run inside a Python environment with `../../extraction/requirements.txt`. A full run takes roughly 40 minutes on an idle machine (an estimate). It writes `sweep.csv`, `select.csv` and [counts.csv](counts.csv), and replaces the results block below.

## Results

* **A mix can be best, by a modest margin.** On the six pre-chosen models it beat the better extreme by more than 10% on 8 of
  19 finished instances, by 1.12x to 1.43x. All eight have wide data (8 to 16 bits), and the winning split was always the natural
  one: control explicit, data symbolic.
* **The large factor is between the extremes.** At 4 bits plain BFS wins by about 5x to 8x. At 16 bits it does not finish in 5 s where the
  symbolic runs take 20 to 90 ms. Counters that advance one step at a time (gbn) are the reverse: only BFS is fast.
* **Picking control explicit without looking is risky.** It was best or close on wide data and did not finish on gbn.
* **Searching over all masks does not pay.** Racing just the two extremes had the lowest mean regret (2.02x) and a worst case of 4.0x.
  Sharing time among all masks cost 7.0x on average, and restarting with doubled budgets 9.8x. Most masks are bad: in the median instance only
  the best one is within a factor of two.
* **A larger gap for the mix exists by construction.** On scramble-8 it beats both extremes by 2.24x, and on scramble-12 it is the only
  mask that finishes. That model was built to show this and is left out of the aggregates.

Callgrind counts, which do not depend on machine load, agree on which side wins in every cell they cover.

<!-- results:start -->
### Partition sweep (median ms, timeout 5 s)

| Instance | Best explicit set | Best | All explicit | All symbolic | Natural split | Slowest | Finished | Within 2x of best | Mix gain |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| peterson-4 | all | 3.6 | 3.6 | 23.1 | 3.6 | 33.4 | 32/32 | 1 | 0.18 |
| dualrail-4 | all | 3.7 | 3.7 | 31.2 | 27.5 | 473 | 16/16 | 1 | 0.15 |
| dualrail-8 | all | 8.8 | 8.8 | 30.4 | 27.3 | >5000 | 5/16 | 1 | 0.32 |
| dualrail-12 | valid,lock | 29.5 | 1523 | 33.1 | 29.5 | >5000 | 5/16 | 4 | 1.12 |
| dualrail-16 | valid,lock | 28.5 | >5000 | 35.4 | 28.5 | >5000 | 4/16 | 4 | 1.24 |
| abp-4 | all | 4.0 | 4.0 | 29.7 | 21.7 | 2749 | 32/32 | 1 | 0.18 |
| abp-8 | ctl,chan | 23.7 | 961 | 29.3 | 23.7 | >5000 | 5/32 | 4 | 1.24 |
| abp-12 | ctl,chan | 22.5 | >5000 | 32.2 | 22.5 | >5000 | 4/32 | 4 | 1.43 |
| abp-16 | ctl,chan | 24.1 | >5000 | 30.9 | 24.1 | >5000 | 4/32 | 4 | 1.28 |
| raft-4 | all | 3.5 | 3.5 | 29.7 | 27.4 | 68.8 | 8/8 | 1 | 0.13 |
| raft-8 | all | 5.6 | 5.6 | 56.1 | 45.3 | >5000 | 3/8 | 1 | 0.12 |
| raft-12 | paused | 58.0 | 411 | 74.2 | 58.0 | >5000 | 3/8 | 2 | 1.28 |
| raft-16 | paused | 65.7 | >5000 | 89.7 | 65.7 | >5000 | 2/8 | 2 | 1.36 |
| reno-4 | all | 3.5 | 3.5 | 27.9 | 31.4 | 186 | 16/16 | 1 | 0.15 |
| reno-8 | all | 12.9 | 12.9 | 36.8 | 31.8 | >5000 | 9/16 | 1 | 0.41 |
| reno-12 | fast,rto | 35.4 | 2458 | 40.1 | 35.4 | >5000 | 9/16 | 4 | 1.13 |
| reno-16 | fast,rto | 39.9 | >5000 | 43.4 | 39.9 | >5000 | 8/16 | 4 | 1.09 |
| gbn-4 | all | 3.8 | 3.8 | >5000 | >5000 | >5000 | 14/16 | 1 | 0.00 |
| gbn-8 | all | 43.8 | 43.8 | >5000 | >5000 | >5000 | 1/16 | 1 | ≤0.0088 |
| gbn-12 | none finished | >5000 | >5000 | >5000 | >5000 | >5000 | 0/16 | | |
| scramble-4 | all | 4.2 | 4.2 | 23.8 | 27.8 | 421 | 8/8 | 1 | 0.15 |
| scramble-8 | lfsr | 127 | 442 | 284 | 127 | >5000 | 3/8 | 1 | 2.24 |
| scramble-12 | lfsr | 1832 | >5000 | >5000 | 1832 | >5000 | 1/8 | 1 | ≥2.73 |

### Online strategies (median ms, regret = time / time of the best mask in the sweep)

| Instance | Best mask | static | extremes | prior | dovetail | doubling |
|---|---:|---:|---:|---:|---:|---:|
| peterson-4 | 3.6 | 15.5 (4.3x) | 4.6 (1.3x) | 16.0 (4.5x) | 4.2 (1.2x) | 4.6 (1.3x) |
| dualrail-4 | 3.7 | 38.9 (10.6x) | 4.7 (1.3x) | 15.3 (4.2x) | 4.9 (1.3x) | 4.9 (1.3x) |
| dualrail-8 | 8.8 | 39.7 (4.5x) | 16.5 (1.9x) | 36.9 (4.2x) | 115 (13.0x) | 90.0 (10.2x) |
| dualrail-12 | 29.5 | 38.0 (1.3x) | 67.4 (2.3x) | 101 (3.4x) | 510 (17.3x) | 937 (31.8x) |
| dualrail-16 | 28.5 | 41.8 (1.5x) | 88.0 (3.1x) | 163 (5.7x) | 600 (21.1x) | 974 (34.2x) |
| abp-4 | 4.0 | 33.5 (8.4x) | 5.2 (1.3x) | 15.6 (3.9x) | 5.7 (1.4x) | 5.0 (1.2x) |
| abp-8 | 23.7 | 34.2 (1.4x) | 70.8 (3.0x) | 94.3 (4.0x) | 883 (37.3x) | 2002 (84.6x) |
| abp-12 | 22.5 | 33.1 (1.5x) | 73.3 (3.3x) | 92.4 (4.1x) | 928 (41.2x) | 1984 (88.0x) |
| abp-16 | 24.1 | 36.7 (1.5x) | 82.3 (3.4x) | 105 (4.3x) | 878 (36.5x) | 1994 (82.8x) |
| raft-4 | 3.5 | 49.2 (14.0x) | 5.1 (1.4x) | 15.3 (4.4x) | 4.6 (1.3x) | 5.0 (1.4x) |
| raft-8 | 5.6 | 75.7 (13.5x) | 6.2 (1.1x) | 17.7 (3.2x) | 6.1 (1.1x) | 6.7 (1.2x) |
| raft-12 | 58.0 | 72.0 (1.2x) | 162 (2.8x) | 312 (5.4x) | 612 (10.6x) | 984 (17.0x) |
| raft-16 | 65.7 | 96.0 (1.5x) | 264 (4.0x) | 344 (5.2x) | 671 (10.2x) | 1911 (29.1x) |
| reno-4 | 3.5 | 40.8 (11.7x) | 4.8 (1.4x) | 15.6 (4.5x) | 4.7 (1.3x) | 5.0 (1.4x) |
| reno-8 | 12.9 | 55.1 (4.3x) | 29.5 (2.3x) | 54.9 (4.2x) | 216 (16.7x) | 245 (18.9x) |
| reno-12 | 35.4 | 47.3 (1.3x) | 103 (2.9x) | 176 (5.0x) | 694 (19.6x) | 985 (27.8x) |
| reno-16 | 39.9 | 51.1 (1.3x) | 102 (2.6x) | 198 (5.0x) | 778 (19.5x) | 1882 (47.2x) |
| gbn-4 | 3.8 | 2915 (762.0x) | 4.3 (1.1x) | 14.3 (3.7x) | 5.1 (1.3x) | 5.2 (1.4x) |
| gbn-8 | 43.8 | >30000 (>685x) | 63.3 (1.4x) | 115 (2.6x) | 483 (11.0x) | 541 (12.4x) |
| scramble-4 | 4.2 | 34.5 (8.1x) | 4.9 (1.1x) | 15.2 (3.6x) | 5.1 (1.2x) | 5.1 (1.2x) |
| scramble-8 | 127 | 151 (1.2x) | 818 (6.4x) | 736 (5.8x) | 1700 (13.4x) | 3806 (30.0x) |
| scramble-12 | 1832 | 2030 (1.1x) | >30000 (>16x) | 11248 (6.1x) | 26244 (14.3x) | >30000 (>16x) |
| Geometric mean, six pre-chosen models | | 5.60x | 2.02x | 4.22x | 7.00x | 9.84x |
| Worst, six pre-chosen models | | 762.0x | 4.0x | 5.7x | 41.2x | 88.0x |
| Not finished, six pre-chosen models | | 1 | 0 | 0 | 0 | 0 |
| Geometric mean, of these, best mask at least 20 ms | | 2.58x | 2.79x | 4.37x | 19.81x | 37.42x |
| Worst, of these, best mask at least 20 ms | | 685.5x | 4.0x | 5.7x | 41.2x | 88.0x |
| Not finished, of these, best mask at least 20 ms | | 1 | 0 | 0 | 0 | 0 |

A cell with any failed repetition is shown as unfinished: 203 failed runs, of which 0 gave up early (UNKNOWN, such as the BFS state limit).

An unfinished run enters the summary at its cap, so those rows are lower bounds.

### Computed findings (six pre-chosen models only)

* A proper mix beat both extremes by more than 10% on 8 of 19 finished instances: dualrail-12 (1.12x), dualrail-16 (1.24x), abp-8 (1.24x), abp-12 (1.43x), abp-16 (1.28x), raft-12 (1.28x), raft-16 (1.36x), reno-12 (1.13x). An unfinished extreme counts at the timeout.
* Median number of masks within twice the best: 1.
* The natural split cost 3.54x the best mask (geometric mean, unfinished runs at the timeout), at worst 1307.2x.
* Strategies by mean regret, best first: extremes 2.02x, prior 4.22x, static 5.60x, dovetail 7.00x, doubling 9.84x.

Mean CPU used by other processes during runs: 0.14 cores.

<!-- results:end -->
<!-- counts:start -->
### Callgrind counts (whole process, unaffected by machine load)

| Instance | Explicit variables | Million instructions | Nodes or states | Transitions | Solver queries | Projections |
|---|---|---:|---:|---:|---:|---:|
| abp-8 | none | 134 | 12 |  | 51 | 60 |
| abp-8 | ctl,chan | 87 | 20 |  | 43 | 36 |
| abp-8 | all | 14927 | 525824 | 1182208 | 0 | 0 |
| dualrail-12 | none | 151 | 4 |  | 37 | 20 |
| dualrail-12 | valid,lock | 123 | 7 |  | 31 | 26 |
| dualrail-12 | all | 10688 | 16642 | 35181188 | 0 | 0 |
| raft-12 | none | 291 | 2 |  | 11 | 2 |
| raft-12 | paused | 251 | 2 |  | 12 | 3 |
| raft-12 | all | 3190 | 4093 | 16764928 | 0 | 0 |
| reno-12 | none | 164 | 3 |  | 28 | 6 |
| reno-12 | fast,rto | 130 | 4 |  | 29 | 8 |
| reno-12 | all | 21343 | 12277 | 100573184 | 0 | 0 |
| gbn-4 | mode,base,rcv | 5423 | 536 |  | 3699 | 2471 |
| gbn-4 | all | 6 | 784 | 2880 | 0 | 0 |
| scramble-8 | none | 2135 | 271 |  | 551 | 271 |
| scramble-8 | lfsr | 872 | 271 |  | 813 | 271 |
| scramble-8 | all | 3769 | 65280 | 16711680 | 0 | 0 |

<!-- counts:end -->

## What a verdict means

`SAFE` is **unbounded**. Every engine runs to a fixpoint, so the property holds at every depth, for the given bit widths and all payloads of those widths. `VIOLATION` is printed only after the path replays through the native Rust step function. A timeout or a solver UNKNOWN is never reported as safe.

## Engine

The baseline idea is control-explicit data-symbolic model checking (Barnat and Bauch, [arXiv 1303.7379](https://arxiv.org/abs/1303.7379), and Bauch, Havel and Barnat, [TOSEM 2016](https://doi.org/10.1145/2888393)). As far as we checked, from abstracts and search summaries only, they store sets of data valuations as bit-vector formulas and use SMT for emptiness and state matching, with quantified and quantifier-free variants. This is our own small implementation of that idea, not theirs, and it does not reproduce their optimizations or numbers.

* **One step definition.** [model.rs](src/model.rs) writes each step once over a `Word` trait, read as `u32` or as Z3 terms.
* **Nodes.** A node is an explicit valuation plus a formula for a set of values of the other variables. Sets waiting at the same explicit valuation are merged.
* **Successors.** If explicit next values are not constant, all-SAT enumerates them.
* **Projection.** The image quantifies away the old data and the payload. We solve equations, split on if-then-else and on union members, split words into bits, expand up to five remaining bits, then try Z3's `qe2` for 100 ms of wall time (so counts can shift slightly on a slow machine). Each step is an equivalence. Anything left stays quantified and goes to Z3's quantified solver.
* **State matching.** Each new disjunct is checked for containment in the union already stored for that explicit valuation. This is exact, so finite systems always reach a fixpoint given enough time.
* **All explicit** bypasses Z3. It is a BFS over packed states that enumerates every payload, with whole states as hash keys. It keeps parent pointers and stops at 28 million states.

## Models

The six models, their widths and the "natural" control labels were fixed before the sweep. The engine was debugged on width 4 to 16 instances of the same models, so it is not blind to them.

| Model | Variables (natural control in bold) | Payload | Property |
|---|---|---|---|
| peterson | **pc0, pc1, f0, f1, turn** | none | Mutual exclusion |
| dualrail | **valid, lock**, word, shadow | w bits | Complementary copies agree after full and byte writes, swaps |
| abp | **ctl, chan**, src, msg, dst | w bits | Alternating-bit protocol delivers the submitted payload |
| gbn | **mode**, base, next, rcv | w bits | Go-back-N window of four, with late acks after rewinding |
| raft | **paused**, matched, next_idx | w bits | Rules for `Progress::maybe_update` |
| reno | **fast, rto**, cwnd, ssthresh | w bits | Rules for `on_loss` and `on_rto` |

`raft` and `reno` are hand transcriptions of the methods used [elsewhere here](../../extraction/), on narrower words. They are not extracted from source. Reno counts in units of 512 bytes, which is exact for whole-MSS flights.

`scramble` is different. We **constructed it after** seeing pilot runs of the others, to show that a wide gap can exist. A w-bit linear-feedback shift register steers a w-bit redundant register. It is left out of every aggregate and says nothing about how often such systems occur.

## Online strategies

Each arm is one mask in a forked process. SIGSTOP and SIGCONT pause it with its state intact, even inside a solver query. One arm runs at a time. The processes are not pinned to a core.

| Strategy | Arms |
|---|---|
| static | One guess, no fallback: explicit iff the variable has at most three bits, or its next value never depends on a payload through any chain of updates |
| extremes | All explicit and all symbolic, equal time |
| prior | A quarter of the time each to the static guess, all explicit and all symbolic, and a quarter spread over all masks |
| dovetail | All K = 2^n masks, equal time |
| doubling | All masks restarted with budgets of 4, 8, 16, ... ms |

### What can be proved

Let T_k be the time mask k needs, p_k its share of the time (summing to 1), and q the 2 ms quantum.

1. **Shares.** The scheduler serves the arm that would have the least time per share after one more quantum. So before mask k finishes, no arm j has used more than p_j (T_k + q) / p_k. Summing over arms, the total is at most **(T_k + q) / p_k for every k at once**. This gives (T + q) K for dovetail, 2 (T + q) against the better extreme for extremes, and for prior a factor below 4 against the static guess and either extreme, and 4K against every other mask.
2. **Restarts.** If the best mask needs T\* > 4 ms, it finishes in the first round with budget b ≥ T\*, and b < 2T\*. All rounds together cost less than 2Kb, so doubling costs less than **4K T\***.
3. **No deterministic strategy can do better without information.** Take any deterministic strategy that sees only whether an arm has finished. Run it with no arm finishing until total time t. Arm k has then used u_k, and the u_k sum to at most t. Now let arm k finish just after u_k. If the strategy promises cost at most c_k T_k for every k, then c_k ≥ t / u_k, so the 1/c_k sum to at most 1. A uniform promise is therefore at least K, and dovetail matches it. A better factor needs a prior, or evidence about the masks.

These bounds assume deterministic run times, that pausing is free and does not change what an arm does, and that arms gain nothing from each other. None of this holds exactly here. Paused processes share caches and all hold memory, and the 100 ms limit on `qe2` keeps running while an arm is paused, so a paused arm can lose a projection it would finish alone and fall back to the quantified solver. Verdicts are unaffected. Forking and switching costs come on top. The comparison is with the best **fixed** mask. We prove nothing about changing the partition during a run, and we did not try it.

## Checks

At width 4, for every model:

* The Z3 step with constants substituted equals the native step, over all payloads and a grid of small and large values of each variable, whether reachable or not.
* For **every mask**, the reachable formulas concretize to exactly the BFS state set.
* For **every mask**, one mutant per model is caught and its witness replayed. The mutants are repeated at width 8 for the natural mask and both extremes.

`--quick` skips the reachable-set check for the two slowest gbn masks. At larger widths only verdicts are compared.

## Limits

* Seven small models are not a sample of real protocols. The width sets most of the outcome, so the sweep varies it instead of picking one value.
* Results for symbolic masks depend on this projection and matching code. An early version sent unions to the solver whole and took 2.7 s instead of about 0.05 s for the all-symbolic mask of abp at width 4 (single runs on a loaded machine). That would have looked like a large win for mixing. A better symbolic engine could still move the crossovers, and gbn is where this one is weakest.
* BFS enumerates every payload value. It does not collapse payloads with the same effect.
* A symbolic run costs several milliseconds for Z3 start-up, which dominates the small instances.
