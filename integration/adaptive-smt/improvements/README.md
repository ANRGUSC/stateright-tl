# What actually speeds up checking? Eight follow-up experiments

The [adaptive SMT study](../README.md) reported that Z3 beat breadth-first search (BFS) by up to 48x. These experiments test
the improvements proposed afterwards, starting with the baseline itself. Every timing here was taken with one benchmark
running at a time on an idle machine.

For a one-page version, see the [executive summary](../EXECUTIVE_SUMMARY.md).

## Short answer

1. **Most of the published speedup came from a weak baseline.** The BFS models stored the step depth in the state, so
   BFS explored every state again at each depth. Without it, BFS is faster than the old SMT path on Raft and Reno at the published
   size. With symmetry reduction it wins the largest Malachite case by about 90x.
2. **SMT keeps two real advantages.** It wins when each step has thousands of possible inputs, and it can prove safety at
   any depth for inputs up to 64 bits. The Raft proof takes about 0.15 s whether inputs go up to 255 or 2^64-2.
3. **Running Z3 inside Rust is the most useful engineering step.** It cuts the fixed cost from about 150 ms to 15 ms
   and moves the Raft and Reno crossover against depth-free BFS from 2,048-4,096 inputs down to 512-1,024.
4. **Mixing explicit and symbolic state helps little.** The best split beat the better pure engine by 1.1x to 1.4x on 8 of 19 instances. Searching for
   that split cost more than it saved. On a larger Raft model, one plain induction query did as well as any mix.
5. **State exploration can speed up hardware proofs.** Listing the reachable control states and giving them to the solver as a
   checked lemma proved 16 of 17 cases. Plain k-induction proved 2. A standard hardware method (PDR) was still faster on 5.
6. **A clever planner is barely needed.** With a spare core, start both engines at once.

## Corrected speedups

BFS time divided by SMT time, so above 1x means SMT is faster. SMT is the original Python path in both columns.

| Case | Published | Against the best single-threaded BFS | What makes that BFS fast |
|---|---:|---:|---|
| Malachite tally, 12 validators | 48.4x | 0.01x | Symmetry: 91 states instead of 2,657,193 |
| Raft progress, 2,048 inputs | 6.2x | 0.70x | No depth, compact state |
| TCP Reno, 2,048 inputs | 7.5x | 0.61x | No depth, compact state |
| FIFO queue, N=9 | 8.9x | 1.67x | No depth |
| FIFO monitor, N=8 | 23.5x | 6.8x | No depth |
| Raft progress, 8,192 inputs | not measured | 10.2x | |
| TCP Reno, 8,192 inputs | not measured | 8.1x | |

**With Z3 inside Rust, SMT wins the 2,048-input cases again**, by about 5.1x on Raft and 3.5x on Reno against the same BFS ([native](native/)).
The published column compares standalone SMT with BFS. The parent README's 8.25x and 7.86x are for its adaptive mode.
The BFS here also answers a stronger question: it reached a fixpoint, so its verdict holds at any depth, for the given size.
SMT was given no symmetry reduction, and we did not measure whether that would help it. [Details](baseline/)

## The experiments

| Experiment | Question | Result |
|---|---|---|
| [baseline](baseline/) | Does the speedup survive a strong BFS? | Mostly not. SMT never wins on four of eight models. It wins on queues from N=9, monitors from N=8, and Raft and Reno from 4,096 inputs |
| [native](native/) | How much of SMT's cost is overhead? | About 130 ms of Python, process and parsing cost. Narrow bit-widths and the QF_BV solver each halve the solving time |
| [unbounded](unbounded/) | Can the same relations prove safety at any depth? | Yes for all eight models, at the sizes tested. The tally needs three invariants, found automatically from templates |
| [partition](partition/) | Which variables should be explicit? | Control explicit, data symbolic is the best mix, by 1.1x to 1.4x on wide data. Racing the two pure engines beats searching |
| [composite](composite/) | Do mixed engines win on a larger Raft leader model? | No. One induction query proves it in 0.3 to 0.7 s for 1 to 4 followers. The best mix ties at 4 |
| [extraction](extraction/) | How much real Rust can be translated? | 31 of 36 methods in four target types, 33 of 77 in five others. Collections, `Option` fields and floats stop it |
| [planner](planner/) | When should SMT join a running BFS? | At once if a core is free. Watching BFS saves about 5% CPU over one learned constant delay |
| [handoff](handoff/) | Can explicit search speed up SMT, including for hardware? | Not for software-style bounded checks. For unbounded hardware proofs, yes: 16 of 17 proved, against 2 for plain induction. Small designs we wrote ourselves |

## Using state exploration to speed up SMT

[handoff](handoff/) tried two directions.

* **Bounded checks: no real gain.** Passing the BFS frontier to Z3 beat the best single engine in 1 of 5 cells, by 6%. The first steps are the
  cheapest ones for Z3, so skipping them saves little.
* **Unbounded hardware proofs: a clear gain on some designs.** The control registers of a FIFO with 8 slots have 2^26 possible values but only 360
  reachable ones. Listing those takes about 0.06 s. With them as a lemma, which the solver checks before use, the proof takes 0.55 s. Plain
  k-induction, Z3's Spacer and ABC's PDR all timed out on that case. PDR won on the arbiter and on a design whose invariant involves data.

Strengthening induction with reachable states is an established idea, so this is evidence about where it helps, not a new method.

## What this means for the research question

The proposal was to choose the explicit/symbolic split online. These results are evidence against that as the main source of speed:

* The gap between the two pure engines was often 10x to 100x or more. The gap between the best mix and the better pure engine was at most 1.43x on
  the models chosen in advance. We could build a model with a larger gap (2.2x or more), but did not find one.
* Without prior information, no deterministic strategy can guarantee better than a factor of K over K candidate splits. The
  [partition README](partition/README.md#what-can-be-proved) proves this.
* In the Raft leader model the encoding mattered far more than the split. Integer arithmetic instead of bit-blasting turned a timeout into 0.1 s of solving.

More promising directions, from what we saw: picking the encoding automatically, finding invariants for unbounded proofs, and per-component
contracts, whose proof cost did not grow with the number of followers. We did not test changing the split during a run.

## How far to trust this

* **One host**, 4 virtual cores, Intel Xeon 2.1 GHz, Z3 4.15.4. The earlier study used a different machine, so compare ratios, not times.
  No hardware counters were available. Instruction counts come from Callgrind.
* **Few models, mostly small and chosen by us.** Crossover sizes describe these models only.
* **Encodings are tested, not proved.** Each is compared with native Rust on exhaustive small scopes, every deliberate mutant is
  caught, and every violation is replayed natively.
* **Reviewed by separate agents**, which fuzzed the translator, the partition engine and the race. They found and fixed two wrong
  translations, a latent shift bug and a rare hang. No recorded verdict changed. The composite model has its own tests but no such independent review.
* **Verdicts differ in scope.** Each README says whether a result is bounded, and for which inputs.

A side finding for Stateright users: `target_max_depth(D+1)` never checks states D steps away (D+2 is needed), and with several threads a depth limit can skip states.

## Reproduce

Linux, Rust, Python 3.10+, Valgrind and a C++ compiler. The full pass takes just under three hours.

```sh
python3 -m pip install -r integration/adaptive-smt/extraction/requirements.txt
git clone https://github.com/circlefin/malachite.git ../malachite
git -C ../malachite checkout 0a7347f3a73202336459626563dfef1bdf9546d1
integration/adaptive-smt/improvements/run_all.sh ../malachite            # everything, one at a time
integration/adaptive-smt/improvements/run_all.sh ../malachite baseline   # one experiment
```

Each `run.py` also takes `--quick`. [measure.py](measure.py) runs every measurement in a fresh process, one at a time. With `BENCH_QUIET=1`, which `run_all.sh` sets, it repeats any
run during which other processes used more than 10% of a core.
