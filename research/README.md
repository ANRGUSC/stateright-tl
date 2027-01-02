# BFS path storage in upstream Stateright

This experiment starts from [stateright/stateright at 86fbdef](https://github.com/stateright/stateright/commit/86fbdeff72dcbfe71abc96a272f03991cbc2af30), the head of master on January 1, 2027 when fetched. The checker source on this branch is the control. Each patch applies independently to that same control.

## What transfers from compact SRTL?

Stateright's on-the-fly BFS keeps fingerprints and pending jobs. It already avoids retaining a full adjacency graph. The useful ideas from [compact SRTL](https://github.com/ANRGUSC/stateright-tl/pull/28) are retaining just the information needed for replay, reconstructing paths only when requested and testing capacity estimates. The workloads reuse SRTL's BFS-numbered inputs. Each checker still explores them through model callbacks.

| Variant | Change |
| --- | --- |
| base | Unmodified upstream BFS |
| [defer](defer.patch) | Move path allocation past fingerprint admission so duplicates incur no path copying |
| [small](small.patch) | Defer, allocate exactly enough path space and remove the unused predecessor value and queued fingerprint |
| [reserve](reserve.patch) | Small plus a visited-map capacity hint. The benchmark supplies the exact state count via SR_HINT. This is an optimistic estimate |
| [parent](parent.patch) | Store predecessor fingerprint and original action index on admission. Keep a root index on each job. Reconstruct the path at a discovery or visitor callback |

The parent variant retains upstream fingerprint semantics. It can pay more per visited state and incurs map lookups when a visitor requests every path. The timing trials use no visitor. Parallel runs allow different witness depths. None of these experiments change DFS, liveness or error handling for fingerprint collisions.

## Results

625 fresh runs across 25 workload and worker-count combinations. Every run agreed on the distinct and generated state counts for its workload. The benchmark checked discovery endpoints and replay. Serial runs also agreed on maximum depth and witness lengths.

| Single-worker workload | Base | Defer | Small | Reserve | Parent |
| --- | ---: | ---: | ---: | ---: | ---: |
| All 15 tables, geometric mean speedup | 1.00× | 1.80× | 2.42× | 2.50× | 2.67× |
| All 15 tables, geometric mean RSS reduction | 0% | ~0% | 12.6% | 13.4% | 12.1% |
| Raft table, ms | 1443 | 970 | 505 | 781 | 445 |
| Raft table, MiB | 270 | 270 | 192 | 192 | 146 |
| Native 15-node ring, ms | 1014 | 376 | 298 | 361 | 265 |
| Native 15-node ring, MiB | 32.0 | 33.4 | 21.2 | 20.2 | 29.8 |
| Native 2PC with 5 managers, ms | 19.05 | 16.77 | 10.33 | 11.35 | 11.73 |
| Native 2PC with 6 managers, ms | 104.06 | 84.57 | 86.51 | 78.78 | 79.45 |
| Native 2PC with 6 managers, MiB | 7.97 | 7.94 | 6.09 | 6.11 | 6.04 |
| Chain, ms | 57.15 | 40.79 | 23.77 | 28.85 | 2.57 |

The two-line move in defer is the smallest change worth discussing upstream. It improved the median on 14 of 15 tables. Small, reserve and parent each improved all 15. Parent avoided repeated copying on the deep chain, while small used less memory on the native ring. Exact capacity hints did not reliably improve time. For the five four-worker cases (two Malachite, vote10, ring13 and native13), geometric mean speedups in column order were 1.00×, 1.65×, 2.74×, 3.11× and 2.93×. Different worker counts were run on different workload sets.

The upstream 2PC example is the most relevant protocol evidence. Here the model clones structured state and updates a message set for each successor. Treat the much larger gains on tables with inexpensive transitions and the deep synthetic chain as workload-specific. Trial ranges overlap for several variants. These tests do not establish a universal fastest representation.

## Methods

Linux AMD EPYC 9V74 shared machine, Rust 1.100.1, release build, no pinning. Five fresh processes per variant and workload, rotating a shuffled variant order so each occupies every position. The timer surrounds BfsChecker::check. Parsing and explicit replay are outside. Memory is whole-process peak RSS from Linux wait4, including parsing, model, runtime and replay. Runtime variability is substantial. See [results.csv](results.csv) for medians, min and max. Aggregate speedup is the geometric mean of baseline time divided by variant time. Memory savings use one minus the geometric mean of variant RSS divided by baseline RSS.

- Tables 0, 1 and 2 are Raft n3 normal d9, Malachite v0 a3 d11 clean and faulty. The other 12 tables are voting, dining philosophers, broadcast and token ring at three sizes each. Inputs are precomputed. These runs exclude the original protocol transition logic.
- Native rings compute successors from the position and pending request mask. The chain has 12,001 states with self-loops and stresses deep traces. These three synthetic models have an always-true safety bit and a target at the last state ID.
- The [driver](../examples/upstream_bench.rs) checks an always-true property to force full exploration, the safety bits and reachability of the last ID. It validates state counts, generated counts including the root and replay endpoints. Single-worker trials also compare depth and witness lengths across variants.
- The 2PC driver uses the model and all three properties from the upstream [two-phase commit example](../examples/2pc.rs), switches to single-worker BFS and checks both agreement witnesses and the consistency invariant. The names 2pc5 and 2pc6 denote the resource manager counts.
- Raw JSON Lines fields are workload, workers, block, variant, elapsed ns, peak KiB, unique states, generated count, depth, first and second witness lengths. The last two are target and safety violation (zero if absent) or abort and commit agreement for 2PC.

## Reproduction

Run from the repository root in a disposable checkout. The scripts apply and reverse patches in that checkout. Use separate output paths to preserve archived runs. To reproduce the input tables see the [original protocol export](https://github.com/ANRGUSC/sanguine-tl/tree/620867ce85423f9f2c26fbd70f3c1f550a8078b6/pilot/ablation/match) and [additional families](https://github.com/ANRGUSC/sanguine-tl/tree/620867ce85423f9f2c26fbd70f3c1f550a8078b6/pilot/ablation/predict). The runner verifies the SHA-256 digests in models.json. The native and 2PC tests need no table exports.

```sh
python3 research/analyze.py
cp research/bench.lock Cargo.lock
bash research/build.sh
gcc research/rss.c -o target/rss
python3 research/run.py /path/to/data > target/new.jsonl
bash research/protocol.sh
python3 research/protocol.py > target/new-protocol.jsonl
bash research/tests.sh
```

Use `python3 research/run.py --native` for just the native and chain tests.
