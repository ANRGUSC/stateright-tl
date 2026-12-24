# Comparison with the earlier search and with Lasso

Three engines answer the same 27 questions (nine formulas, each with no, weak and strong fairness) on the same graphs:

* **kernel**: `Graph::check` in this checkout, decided by the [verified kernel](../../docs/temporal/verified.md).
* **base**: `Graph::check` at `745fecb`, the last revision that used `tlx-live`.
* **lasso**: the [Lasso](https://github.com/verse-lab/Lasso) model checker at `221eed6`, a separate implementation in Lean.

```sh
RELAY=1 integration/lasso/run.sh    # without RELAY the largest model is left out. RUNS and LARGE_RUNS set the repetitions
```

It needs Linux, Rust, Python 3, GNU `time` and `elan` or a matching `lake`. The *Lasso comparison* workflow runs it. The script fails if
an engine disagrees or gives no answer, if the two builds explore different graphs, or if the `race` model no longer separates weak from strong fairness.

## Result

[Run 51541773302](https://github.com/ANRGUSC/stateright-tl/actions/runs/51541773302) at `1a1d068`: **all 216 answers agree.** These are the 162 of the
original comparison, 27 on `race` and 27 on the relay-enabled model. All 143 counterexamples per Rust engine passed replay on the original closures.

`race` alternates between two states and can escape from one of them. The goal is reached under strong fairness of the escape but not
under weak fairness, since the escape is enabled again and again but never continuously. The answers to "eventually the goal" are violated, violated and verified.

### Checking

Time in milliseconds for all questions with that answer, median of five runs (three for the two large models), with the range in brackets.

| Model, states | Answers | kernel | base | lasso |
|---|---|---|---|---|
| malachite, relay, 986,231 | 14 verified | **7,571** (7,546 to 7,579) | 13,555 (13,503 to 13,969) | 33,906 (33,854 to 34,087) |
| | 13 violated | 5,372 (5,304 to 5,394) | 12,921 (12,827 to 12,981) | **1.85** (1.85 to 1.86) |
| malachite, no relay, 694,774 | 6 verified | **1,848** (1,815 to 1,896) | 2,989 (2,961 to 3,052) | 6,541 (6,530 to 6,545) |
| | 21 violated | 6,554 (6,392 to 6,575) | 14,544 (14,480 to 14,611) | **4,434** (4,433 to 4,438) |
| malachite, small, 10,136 | 14 verified | **41.0** (39.9 to 42.6) | 63.3 (62.4 to 64.2) | 245.8 (243.8 to 246.2) |
| | 13 violated | 28.3 (28.1 to 29.6) | 64.8 (64.2 to 65.8) | **1.14** (1.11 to 1.15) |
| leader, 16 | 27 violated | **0.45** (0.44 to 0.48) | 0.48 (0.45 to 0.49) | 1.21 (1.20 to 1.23) |
| leader with deferral, 16 | 27 violated | **0.42** (0.42 to 0.43) | 0.44 (0.43 to 0.45) | 1.14 (1.11 to 1.22) |
| heartbeat with partitions, 5 | 14 verified | 0.116 (0.115 to 0.133) | **0.093** (0.090 to 0.108) | 0.426 (0.404 to 0.466) |
| | 13 violated | **0.120** (0.118 to 0.125) | 0.125 (0.123 to 0.134) | 0.667 (0.647 to 0.897) |
| heartbeat, 2 | 20 verified | 0.110 (0.108 to 0.112) | **0.097** (0.088 to 0.099) | 0.514 (0.504 to 0.558) |
| | 7 violated | 0.045 (0.043 to 0.045) | **0.042** (0.041 to 0.043) | 0.283 (0.280 to 0.285) |
| race, 3 | 5 verified | 0.029 (0.028 to 0.029) | **0.023** (0.022 to 0.023) | 0.128 (0.126 to 0.131) |
| | 22 violated | 0.157 (0.154 to 0.175) | **0.147** (0.140 to 0.158) | 0.656 (0.650 to 0.692) |

* Against the search it replaced, the kernel takes 35 to 44 percent less time on verified and 55 to 58 percent less on violated answers for the three
  malachite models. On models of up to five states it can take up to about a quarter more, which is 0.02 ms for all questions of that kind together.
* **Lasso is much faster on many violations**, by a factor of 2,900 on the relay model. It stops at the first counterexample, while the kernel builds the
  reachable product before it judges it. Stopping early is the clearest improvement left.

### Other stages

Milliseconds, median. Explore and export are Rust. Export writes the graph that Lasso parses. Replay checks all counterexamples of one run on the original closures.
Checking already includes one replay in the kernel and one on the closures.

| Model | Explore | Export | Parse (Lasso) | Replay, kernel | Replay, base |
|---|---|---|---|---|---|
| malachite, relay | 2,733 | 340 | 570 | 0.005 | 0.242 |
| malachite, no relay | 1,920 | 237 | 407 | 0.025 | 0.830 |
| malachite, small | 23.2 | 0.95 | 4.8 | 0.004 | 0.021 |

The other models take less than 0.2 ms at every stage.

### Memory

Median peak resident memory of the whole process in MiB. The Rust processes hold the model's states. The Lasso process holds only the numbered graph, so its figure
is not comparable.

| Model | kernel | base | lasso |
|---|---|---|---|
| malachite, relay | 1,507 | 1,793 | 624 |
| malachite, no relay | 1,089 | 1,269 | 363 |
| malachite, small | 18.4 | 20.8 | 77.7 |

All of this is one run on one shared GitHub runner. The ratios between engines are more reliable than the absolute numbers.
