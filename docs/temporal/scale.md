# WP1 · Scaling finite checks

Normal builds do not compile the temporal engine or SQLite. Enable `temporal` for in-memory graphs, parallel checking and general LTL. Use `temporal-disk` to add bundled SQLite for exact exploration, invariant queries, unconditional eventuality and fair LTL. The larger examples are experimental.

## Restartable exploration

For a model whose states have lossless serde JSON round trips, stable Eq and Hash, and whose actions implement Clone, call

```rust,ignore
use stateright::temporal::{DiskGraph, Limits, Mode, Reason, Verdict};

let mut graph = DiskGraph::explore(
    &model, Mode::Terminal, Limits::default(),
    "run.db", "model-v4/config-7/build-12", 4096,
)?;
let verdict = graph.eventually(|s| s.done);
if let Verdict::Violated(ref t) = verdict {
    assert!(graph.replay(t)?);
}
```

Use a private, dedicated, local file. Pass the same path and revision to resume. Pin model code, configuration, codec, toolchain, architecture and action order. Change the revision and use a fresh file on any change. Keep SQLite journal files together after a crash. The revision is caller-supplied and does not authenticate any artifact. Do not load files from an untrusted party.

Dense IDs encode the BFS queue. Each transaction saves a consecutive batch of expanded rows, all their outgoing slots and newly discovered targets, parent pointers, counters and the next unexpanded ID. SQLite rolls back an interrupted batch. A storage failure, lock conflict, failed round trip, empty initial set, boundary cut or limit returns an error. Only a closed graph is exposed. Every state in the same hash bucket is decoded and compared with Eq. An action index is the ordinal before filtering invalid actions. The silent slot has no index.

On reopen, the engine checks the mode, revision, physical consistency, counts and budgets. It replays committed rows against the current Rust model and checks root coverage, discovered parents and pending states. This conservative audit costs a scan and repeated model calls. It saves rediscovery and index construction. It cannot validate future behavior of a nondeterministic callback. A custom Hash must be stable across processes, including collection iteration order. The JSON round trip must preserve all model observations. Use an explicit state codec type for non-string map keys or other non-JSON data.

Disk DFS stores its colors, parent and continuation slot in a temporary SQLite table. It follows only avoiding paths. An active successor closes a cycle, a finished successor is a join. The graph traversal performs linear numbers of logical visits and indexed lookups, with B-tree access costs. The returned trace itself, callback action lists, initial states and large individual values still need memory. Reopening recovers exploration only. Interrupted queries restart from the beginning. The logical byte cap charges encoded state bytes plus 40 per state and 32 per edge. It excludes physical pages, indexes, journals, callback allocations and search scratch. No automatic disk quota is imposed.

## Parallelism

* `Graph::parallel` distributes expensive transition generation over batches. Discovery order is stable.
* `Graph::batch(workers, &queries)` takes a slice of functions or closures of a single type from a shared graph to Verdict. Results retain input order. Build formulas inside each query. Run limits apply separately to products and aggregate memory can multiply.
* `Graph::components(workers)` labels each SCC by its minimum vertex ID. One worker uses iterative Kosaraju. More workers compute the forward and backward sets of a pivot concurrently. Their intersection is one SCC. Each remaining SCC lies wholly in one of the other three membership classes. Independent Kosaraju passes use a shared reverse adjacency index in compressed sparse row format. This bounded split costs linear work and memory and uses at most three simultaneous workers. Skewed partitions can leave workers idle.
* `Graph::parallel_eventually(workers, p)` first marks states reachable from avoiding roots along avoiding paths. All SCC operations stay inside that mask. An internal edge identifies a cyclic SCC even for a singleton. Following internal edges until a vertex repeats gives a nonempty cycle. Use the avoiding discovery tree for the prefix. No reductions are enabled.

## Hard address-space guard and experiments

From the root on Linux run

```sh
cargo build --release --features temporal-disk --example scale
python3 validation/guard.py 96 300 target/release/examples/scale 1000000 target/tree.db
python3 validation/guard_test.py
python3 validation/scale.py 1000000
python3 validation/recovery.py 10000000
for w in 1 2 3
do
    python3 validation/guard.py 1024 90 target/release/examples/scale 1000000 ram 1 "$w"
done
```

The guard arguments are MiB of virtual address space, wall seconds, then a trusted single-process executable and its arguments. The child emits exactly one JSON verdict or report to stdout. The parent sets hard and soft RLIMIT_AS before exec, disables core dumps and withholds output until successful exit. Timeout, cancellation, nonzero status, signal or unreadable output yields Inconclusive. A signal alone cannot establish the cause. The supervisor is outside the limit. The limit includes mapped files, libraries and thread stacks, and differs from an RSS cap or an aggregate cgroup limit. This tool does not sandbox untrusted code. Do not launch through Cargo. Stderr is diagnostic. A CLI Inconclusive exits with status 2.

[Raw results](../../validation/million.csv) are one release run per configuration on the development host. Each vertex has two outgoing edges. Absent children give self-loops and the property is eventual arrival at a vertex with a missing child. The disk run used 15,548 KiB peak RSS and 81,870,848 database bytes, compared with 262,964 KiB peak RSS for serial in-memory exploration. Times were 14.038 s and 0.589 s respectively. With serial exploration and SCC analysis, one, two and three workers took 1.258, 0.874 and 0.737 s total. These single measurements do not demonstrate general speedups. The simple DFS remains the default.

## LTL and regeneration trials

`DiskGraph::check` regenerates action labels from the audited graph. It builds indexed temporary product tables and keeps DFS continuations, reachability and parent data in SQLite. Iterative Kosaraju passes identify recurrent components. Remove enabling states for unsatisfied strong pairs and repeat, retaining prefix access through those states. Weak requirements and until acceptance need a hit inside the component. Returned tours are projected and replayed against the model, including full source rows for enabledness. The query rolls back temporary data. Provide sufficient temporary storage. Query restart, simultaneous disk and parallel search, and a hard total disk quota are outside this API. Replaying a long trace or a very large neighborhood can still require substantial RAM.

`Graph::check_parallel` distributes cyclic components across groups for both fairness feasibility and LTL acceptance. A recurring walk lies within one component. Preserve the original enabledness bits, solve inside the groups, and restore a reachable prefix from the full graph. A giant SCC still requires serial work within that SCC. The 100k tree trial for eventual permanent leaf arrival with strong fairness of descent took 624, 479, 627 and 474 ms median for 1, 2, 4 and 8 workers respectively with serial exploration. The workers are an upper bound. See [individual observations](../../validation/scale_extended.csv).

`dense_eventually` takes models with State = usize in a caller-supplied range and regenerates successors in two passes. First check all reachable rows, then search the avoiding subgraph. Hop IDs are raw states. Depth is DFS stack depth, logical bytes cover two bits per possible state. Add stack, row and user allocations separately. This is for simple F without fairness. Results include 8,192 three-state graph/mode/predicate comparisons. A 100M-state test with 200M edges used 25,000,000 color bytes and completed in 4.636 seconds. Cheap integer callbacks and the shallow tree make this a specialized case.

Use fresh database paths to measure build plus query. Set SQLITE_TMPDIR to a writable directory with sufficient space. The model guarantees progress even without the descent assumption. The fair query exercises overhead.

```sh
cargo build --release --features temporal-disk --example scale
export SQLITE_TMPDIR="$PWD/target"
python3 validation/guard.py 96 600 target/release/examples/scale 1000000 target/fair.db ltl
python3 validation/guard.py 96 120 target/release/examples/scale 100000000 dense
for w in 1 2 4 8
do
  for sample in 1 2 3
  do
    python3 validation/guard.py 1536 120 target/release/examples/scale 100000 ram 1 "$w" ltl
  done
done
python3 validation/faults.py
```

In the fault trial, 1 KiB, 1 MiB and 6 MiB file limits each interrupted a worker and yielded Inconclusive. A later uncapped-file run completed with 60,000 states and 120,000 edges. For an optional Linux cgroup v2 trial, use `python3 validation/cgroup.py "$DELEGATED_PARENT" 128 120 target/release/examples/scale 100000 dense` with an already delegated memory controller. The supervisor creates a child group and also applies RLIMIT_AS. The missing-delegation test withheld success. Live group enforcement is untested here. Do not rely on it pending validation on a delegated host.
