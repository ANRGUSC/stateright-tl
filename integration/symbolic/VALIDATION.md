# Spock validation on the symbolic branch

Recommendation: retain the opt-in sequential API on the research branch pending a guard against frequent failed proofs. Do not enable it by default. The race is an external benchmark prototype. It launches two workers and measures elapsed time, not total CPU or peak memory.

## Reproduce

From integration/symbolic on Linux with the native SPOCK and MANYAN binaries described in [INDUCTION.md](INDUCTION.md), run the following. The upstream test downloads hash-pinned source archives.

```sh
python3 tests/upstream.py
python3 validate_portfolio.py
python3 validate_edges.py
```

The first test passed against the pinned Raft, TCP Reno and ring methods on all 4096 four-step traces over eight inputs and 4096 eight-step sequences covering each first input and boundary values. This validates the existing clean Rust abstractions on those samples.

The second script builds a disposable copy of the crate with test hooks, then records [336 observations](validation.csv). The third uses that build to enumerate every reachable Rust state at alphabet size 16. For each source it runs the generated transition in Spock once per possible input with a tag retaining the input, requiring 17 distinct states including the source. It checks every output field and safety label against Rust. All 208 clean and 400 mutant Raft edges and 208 clean and 224 mutant Reno edges agreed. Four intentionally incorrect expectations were rejected. These two comparisons cover different domains. They do not establish universal translation equivalence or directly compare Spock with upstream on the wide alphabets.

## Dispatch results

Manyan 0.36.2 configured, Z3 unset, Spock 0.22.0. Seven randomized policy orders per row, depth six. Median wall time in ms includes outer process launch and losing process group cleanup. Auto is the existing dispatcher. Portfolio is sequential proof first after the cheap probe. Race starts standalone proof and auto in separate process groups, alternates launch order, accepts the first conclusive answer and kills the other group. Proof alone cannot report violations. A bounded win forfeits any later proof. This harness cannot detect disagreements after cancellation.

- ok uses the unchanged workload.
- gap adds a monitor alternating between 0 and 2. Unreachable 1 can reach forbidden 3, so induction fails on a safe system.
- late triggers forbidden 3 on the largest input. It escapes the cheap probe but is reachable in one step.
- mutant uses the existing easily triggered component fault.

| Case | Auto | Portfolio | Race | Race proof wins / 7 |
|---|---:|---:|---:|---:|
| raft 512 ok | 84.89 | 12.38 | 13.69 | 7 |
| raft 512 gap | 85.21 | 92.61 | 87.42 | 0 |
| raft 512 late | 10.78 | 21.82 | 14.86 | 0 |
| raft 512 mutant | 1.55 | 1.68 | 2.87 | 0 |
| raft 2048 ok | 90.36 | 14.14 | 17.75 | 7 |
| raft 2048 gap | 69.00 | 85.90 | 68.57 | 0 |
| raft 2048 late | 11.29 | 21.74 | 11.19 | 0 |
| raft 2048 mutant | 1.42 | 1.30 | 1.42 | 0 |
| reno 512 ok | 29.06 | 16.27 | 19.33 | 7 |
| reno 512 gap | 26.66 | 47.40 | 28.13 | 0 |
| reno 512 late | 9.76 | 30.84 | 11.68 | 0 |
| reno 512 mutant | 1.41 | 2.16 | 1.68 | 0 |
| reno 2048 ok | 34.12 | 21.00 | 22.82 | 7 |
| reno 2048 gap | 36.29 | 53.06 | 35.79 | 0 |
| reno 2048 late | 11.22 | 29.42 | 11.12 | 0 |
| reno 2048 mutant | 1.74 | 1.63 | 1.99 | 0 |

Across 112 calls per policy, total wall times were 3.934 s, 3.643 s and 2.663 s respectively. Sequential saved 7.4% and racing saved 32.3% relative to auto. All policies replayed all 56 violations per policy. Both Spock policies proved the 28 clean cases and returned bounded safety for all 28 gap cases. All 56 sequential gap and late calls produced a failed induction report before fallback. Differences of per-case medians versus auto ranged from +7.40 to +21.08 ms for those eight cases. These are end-to-end differences, not isolated solver timings.

This mix deliberately assigns half the weight to failed induction. Real prevalence is unknown. Retry the cheap probe before launching both workers, avoid repeated induction on previously unsuccessful identical obligations, and measure CPU, memory and cancellation under load before promoting concurrent execution. Keep any eventual merge scoped to symbolic research until the default branch has the underlying dispatcher.
