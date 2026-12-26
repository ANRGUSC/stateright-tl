# Compact serial exploration pilot

On a bounded request/acknowledgment model, combining four changes reduced median
construction time from 125.44 ms to 50.27 ms (2.50× throughput) and peak RSS
from 73.78 to 53.49 MiB (27.5% less). The median of the 12 within-round
speed ratios was 2.42×. All 12 favored the combined variant. On the **same
packed model** the stock builder took 76.46 ms, so the builder improvement
alone was 1.52×. Packing is a model author optimization here.

## Scope and controls

The example has 11 independent clients. Each advances from idle to pending
to acknowledged, once each, in arbitrary order. This stresses exact lookup
at joins with cheap successors. There are 177,147 states, 1,299,079 edges
including one terminal self-loop and a maximum BFS depth of 22. No network
queues, payloads, failures or fairness assumptions enter these timings.
Do not project the result onto consensus or the TLA+ interpreter.

Each mask selects a combination of four changes by adding the bit values.

* 1 packs eleven byte phases into a u32 using two bits each.
* 2 stores only u32 IDs in a hashbrown table. Candidate equality reads the
  full canonical state, even when all hashes collide. Rehashing also reads
  canonical states and may cost more for large graphs.
* 4 drains and reuses action and successor buffers across rows.
* 8 reserves the known edge count per row, including the completion edge.
  This preserves individual vectors and public edge slices. It is not CSR.

Masks 16 and 17 use Graph::explore with byte and packed states respectively.
Mask 0 controls for the pilot's simpler serial loop, which skips the outer
batch vector. Only the opt-in temporal-pilot feature exposes Graph::pilot.
Both builders share discovery limits, parent records and edge accounting.
Logical byte limits are unchanged and do not measure actual allocator use.

## Release medians

Build covers graph construction, including dropping the visited table.
Checked covers build plus count and depth checks, eventual acknowledgment,
a deliberately failing invariant and witness replay. Neither includes
process startup, printing or graph destruction. Peak is Linux VmHWM through
the checks. Each round uses one fresh process per mask in shuffled order.
There were 12 rounds, no discarded timings. Rust 1.90.0, Linux x86-64,
AMD EPYC 9V74, one serial worker, shared host, no CPU pinning.
[Raw timings](../../validation/compact.csv) use microseconds and KiB.

| Mask | Build ms | Checked ms | Peak MiB |
|---:|---:|---:|---:|
| 16 | 125.44 | 138.14 | 73.78 |
| 17 | 76.46 | 87.87 | 69.35 |
| 0 | 122.97 | 135.44 | 73.96 |
| 1 | 79.54 | 91.73 | 69.35 |
| 2 | 108.22 | 120.43 | 69.04 |
| 4 | 109.49 | 120.73 | 72.45 |
| 8 | 115.4 | 128.2 | 60.88 |
| 3 | 74.5 | 86.06 | 66.39 |
| 7 | 61.2 | 72.63 | 66.35 |
| 15 | 50.27 | 59.65 | 53.49 |
| 14 | 87.78 | 98.3 | 54.67 |
| 13 | 54.98 | 64.47 | 56.38 |
| 11 | 62.89 | 72.64 | 53.5 |
| 5 | 65.2 | 75.69 | 69.35 |
| 6 | 99.05 | 110.42 | 67.58 |
| 9 | 71.99 | 82.37 | 56.37 |
| 10 | 100.29 | 111.98 | 56.01 |
| 12 | 107.85 | 117.87 | 59.68 |

The largest standalone gain was packing. Removing only the ID table from
the combined configuration raised build time from 50.27 to 54.98 ms.
The table won 10/12 paired rounds in that comparison. Treat that smaller
gain as provisional. With byte states alone, all three builder changes
still produced a 1.43× speedup over stock. Test on a payload-heavy model
before changing defaults. No Lean correspondence claim extends to the new
builder from these tests.

## Reproduction

Run at repository root on Linux.

```sh
cargo test --release --features temporal-pilot --example compact
cargo test --release --features temporal-pilot --lib --test temporal
cargo build --release --features temporal-pilot --example compact
python3 validation/compact.py > /tmp/compact.csv
```

The example tests compare both completion modes across every combination
against stock, checking ordered decoded states, roots, edge targets, action
indices, labels and two verdicts. A small chain forces hash collisions,
duplicate roots, filtered actions and parallel transitions. It checks
depth, edge, byte and state cutoffs, LTL and a replayable stuttering cycle.
