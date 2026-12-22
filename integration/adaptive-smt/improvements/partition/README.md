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

The Callgrind counts below do not depend on machine load and support these readings. They cover hand-picked cells, not all masks.

* **A mix can be best, by a modest margin here.** Next to the all-symbolic mask, making the small control variables explicit saved instructions in every counted cell of abp, dualrail, raft and reno, but by a factor below two.
* **The large factor is between the extremes.** Once payloads are wide enough, all-explicit BFS costs 20 to 170 times more than either symbolic choice in those cells. On gbn, whose data are counters that advance one step at a time, BFS costs about a thousandth of the mix we counted.
* **A larger gap for the mix exists by construction.** On scramble-8 the mix is cheaper than both extremes by more than a factor of two.

Which mask is best overall, how far the online strategies fall short, and how these ratios look in wall time must be read from the computed findings of the full run.

<!-- results:start -->
No full run has been recorded yet. `python3 run.py` fills this block.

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
| raft-12 | none | 156 | 2 |  | 11 | 2 |
| raft-12 | paused | 144 | 2 |  | 12 | 3 |
| raft-12 | all | 3190 | 4093 | 16764928 | 0 | 0 |
| reno-12 | none | 177 | 3 |  | 28 | 6 |
| reno-12 | fast,rto | 132 | 4 |  | 29 | 8 |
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
