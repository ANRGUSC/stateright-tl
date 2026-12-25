# Comparison with the earlier search and with Lasso

Three engines answer the same 27 questions (nine formulas, each with no, weak and strong fairness) on the same graphs:

* **kernel**: `Graph::check` in this checkout, decided by the [verified kernel](../../docs/temporal/verified.md).
* **base**: `Graph::check` at `745fecb`, the last revision that used `tlx-live`. Set `BASE` to a full commit hash to compare with another.
* **lasso**: the [Lasso](https://github.com/verse-lab/Lasso) model checker at `221eed6`, a separate implementation in Lean.

```sh
RELAY=1 integration/lasso/run.sh    # without RELAY the largest model is left out. RUNS and LARGE_RUNS set the repetitions
```

It needs Linux, Rust, Python 3, GNU `time` and `elan` or a matching `lake`. The *Lasso comparison* workflow runs it. The script fails if
an engine disagrees or gives no answer, if the two builds explore different graphs, or if the `race` model no longer separates weak from strong fairness.

## Result

[Run 51548521497](https://github.com/ANRGUSC/stateright-tl/actions/runs/51548521497) at `4034845`: **all 216 answers agree.** These are the 162 of the
original comparison, 27 on `race` and 27 on the relay-enabled model. All 143 counterexamples per Rust engine passed replay on the original closures.

`race` alternates between two states and can escape from one of them. The goal is reached under strong fairness of the escape but not
under weak fairness, since the escape is enabled again and again but never continuously. The answers to "eventually the goal" are violated, violated and verified.

### Checking

Time in milliseconds for all questions with that answer, median of five runs (three for the two large models), with the range in brackets.

| Model, states | Answers | kernel | base | lasso |
|---|---|---|---|---|
| malachite, relay, 986,231 | 14 verified | **10,513** (10,446 to 10,524) | 18,580 (18,054 to 18,772) | 47,278 (47,194 to 47,537) |
|  | 13 violated | 7,339 (7,326 to 7,384) | 18,409 (17,865 to 19,168) | **2.25** (2.23 to 2.33) |
| malachite, no relay, 694,774 | 6 verified | **2,592** (2,548 to 2,601) | 3,809 (3,804 to 3,969) | 9,907 (9,567 to 9,908) |
|  | 21 violated | 8,964 (8,829 to 8,975) | 20,451 (19,606 to 20,491) | **6,576** (6,548 to 6,682) |
| malachite, small, 10,136 | 14 verified | **62.3** (60.9 to 74.5) | 98.9 (96.8 to 106.9) | 359.3 (356.4 to 364.7) |
|  | 13 violated | 43.7 (42.3 to 49.0) | 94.7 (90.7 to 97.4) | **1.73** (1.68 to 1.83) |
| leader, 16 | 27 violated | 0.627 (0.579 to 0.645) | **0.600** (0.582 to 0.611) | 2.13 (1.86 to 2.42) |
| leader with deferral, 16 | 27 violated | 0.566 (0.543 to 0.608) | **0.552** (0.540 to 0.571) | 1.88 (1.68 to 2.45) |
| heartbeat with partitions, 5 | 14 verified | 0.145 (0.142 to 0.150) | **0.106** (0.104 to 0.107) | 0.558 (0.550 to 0.645) |
|  | 13 violated | **0.154** (0.152 to 0.156) | 0.156 (0.155 to 0.158) | 1.07 (0.948 to 1.12) |
| heartbeat, 2 | 20 verified | 0.139 (0.139 to 0.140) | **0.112** (0.111 to 0.115) | 0.721 (0.699 to 0.846) |
|  | 7 violated | 0.055 (0.055 to 0.056) | **0.051** (0.050 to 0.052) | 0.396 (0.394 to 0.429) |
| race, 3 | 5 verified | 0.038 (0.038 to 0.039) | **0.030** (0.029 to 0.030) | 0.217 (0.199 to 0.278) |
|  | 22 violated | 0.197 (0.191 to 0.223) | **0.167** (0.163 to 0.171) | 0.972 (0.940 to 1.37) |

* Against the search it replaced, the kernel takes 32 to 43 percent less time on verified and 54 to 60 percent less on violated answers for the three
  malachite models. On the models of up to 16 states it can take longer, by up to 37 percent or 0.04 ms for all questions of that kind together.
* **Lasso is much faster on many violations**, by a factor of about 3,300 on the relay model. It stops at the first counterexample, while the kernel builds the
  reachable product before it judges it. Stopping early is the clearest improvement left.

### Other stages

Milliseconds, median. Explore and export are Rust. Export writes the graph that Lasso parses. Replay checks all counterexamples of one run on the original closures.
Checking already includes one replay in the kernel and one on the closures.

| Model | Explore | Export | Parse (Lasso) | Replay, kernel | Replay, base |
|---|---|---|---|---|---|
| malachite, relay | 3,910 | 380.4 | 859.7 | 0.005 | 0.289 |
| malachite, no relay | 2,843 | 270.4 | 601.0 | 0.036 | 0.950 |
| malachite, small | 32.3 | 2.12 | 7.45 | 0.005 | 0.030 |

The other models take less than 0.3 ms at every stage.

### Memory

Median peak resident memory of the whole process in MiB. The Rust processes hold the model's states. The Lasso process holds only the numbered graph, so its figure
is not comparable.

| Model | kernel | base | lasso |
|---|---|---|---|
| malachite, relay | 1,509 | 1,793 | 623.5 |
| malachite, no relay | 1,093 | 1,269 | 363.6 |
| malachite, small | 18.4 | 20.8 | 77.5 |

All of this is one run on one shared GitHub runner. An [earlier run](https://github.com/ANRGUSC/stateright-tl/actions/runs/51541773302) with fixed-size hash tables was on a machine about 1.4 times faster and gave the same answers and similar ratios. The ratios between engines are more reliable than the absolute numbers.
