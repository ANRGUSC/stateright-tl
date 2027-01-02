# Automatic symbolic safety checks

The dispatcher operates on the symbolic Problem representation. It cannot infer
a transition system from arbitrary Rust or replace fair LTL or CTL* checking.
The opt-in symbolic CLI enables induction when SPOCK points to a native binary.
Use native, single-process solvers. Cancellation kills and reaps the immediate
solver child and joins both threads. Wrapper grandchildren are outside its scope.

For automatic checks with at least 512 input choices, depth at least two and
at least 100 ms remaining, a short repeated-input probe can return a replayed
violation before solver startup. Eligible models must pass validation, and
Spock's translation must establish a closed arithmetic box. An unsuccessful
proof or unsupported translation cannot establish safety.

| Available resources | Policy |
|---|---|
| Unknown memory, below 48 MiB or no CPU budget | Original bounded dispatcher |
| At least one CPU and 48 MiB | Sequential induction with bounded fallback |
| At least two CPUs, 96 MiB and Manyan or Z3 configured | Race induction against bounded checking |

The last matching row applies. Thresholds provide headroom over earlier observed
33 and 48 MiB peaks. These are scheduling heuristics. They do not enforce solver
memory limits or reserve resources across simultaneous requests. Detection uses
available parallelism, Linux MemAvailable and visible cgroup v2 ancestor limits.
SRTL_CPUS and SRTL_MEMORY_MIB cap the detected values. A caller can supply a
per-request allocation via Problem::with_resources. CPU capacity does not
measure instantaneous load. Without memory data, use that API for explicit budgets.

Induction gets up to 250 ms or a quarter of the timeout, whichever is smaller.
A failed proof leaves the bounded path available. In a race, the first conclusive
result wins. Bounded success can therefore finish before an unbounded proof.
Use adaptive portfolio to prefer a proof. The original dispatcher is available
as adaptive baseline. Historical tables in INDUCTION.md and VALIDATION.md use
auto for the old baseline and race for an external two-process prototype.

## Reproduction

Set MANYAN, Z3 and SPOCK to native executables. Runs below used Manyan 0.40.2,
Z3 5.5.0 and Spock 0.22.0. As in earlier experiments, the two Spock-specific
scripts unset Z3. The general engine comparison includes Z3.

```sh
cargo build --release --locked --bins
cargo test --release --locked
python3 bench_resources.py > resources.csv
python3 validate_edges.py
python3 bench_induction.py > dispatch-induction.csv
SRTL_TRIALS=dispatch-trials.csv python3 bench.py > dispatch-engines.csv
```

## Research run

The Linux worker exposed nine CPUs and over 6 GiB available, allowing races.
The 16-case Raft and Reno matrix includes clean proofs, safe but noninductive
cases, late bugs and early bugs. Seven randomized timing repetitions per case
used child user plus system time, including solver cancellation and cleanup.
Five separate repetitions sampled process-group RSS at roughly 200 µs plus
scan time. Shared pages may count twice and short peaks may be missed.

| Policy | Mean elapsed ms | Mean CPU ms | Median peak MiB | Largest peak MiB |
|---|---:|---:|---:|---:|
| Bounded baseline | 28.96 | 28.56 | 11.89 | 15.50 |
| Sequential proof first | 30.25 | 30.08 | 29.85 | 33.07 |
| Resource-aware auto | 23.55 | 33.51 | 36.21 | 45.75 |

Auto reduced elapsed time by 18.7% and increased CPU time by 17.3%.
It proved 27 of the 28 clean timing cases. Bounded checking finished first
once. Every policy detected all 56 violations per timing series. On the
noninductive safe cases, auto averaged 66.21 ms versus 54.33 ms for baseline.
For late bugs, auto took 10.39 ms versus 9.29 ms for baseline and 23.23 ms
for sequential induction.

In the separate 390-run component benchmark (five repetitions, 26 cases),
the 30 eligible safe runs took 1.350 s bounded, 0.341 s sequential and
0.386 s automatic. Both proof policies proved all 30. Across all 130 calls
per policy, totals were 19.038, 18.273 and 18.141 s respectively. Tally
consumed over 17 s per policy and skipped induction. All policies replayed
all 65 faulty runs. The independent Spock transition check covered 1,040
rows. Some local test compilation overlapped the tally runs, so small
differences in the full totals should be treated cautiously.

Keep Spock configuration optional. Prefer sequential proof when proof
strength matters more than latency. Use the bounded baseline for
memory-sensitive environments. Results apply to these component workloads.

The general suite completed 720 checks (36 cases, five trials, four modes).
Each mode found all 90 injected violations. Automatic checking returned
68 bounded successes and 22 induction proofs. BFS won 120 calls including
probes, Manyan 38 and Spock 22. Z3 passed its 180 explicit checks and was
also exercised separately as fallback with Manyan and Spock unset.
