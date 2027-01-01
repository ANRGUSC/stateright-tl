# Checking SRTL delivery properties with Spock 0.22.0

Run from the repo root with Node/npm and Rust installed.

```sh
prefix=$(mktemp -d)
npm install --prefix "$prefix" spock-cli@0.22.0
export PATH="$prefix/node_modules/.bin:$PATH"
cargo run --release --features temporal --example spock
```

The [example](../examples/spock.rs) prints a temporary directory. Inspect retry-AF-false.spock and retry-AF-true.spock there. Run either with `spock check FILE --json --no-cache`. Exit 1 with the named property failure is expected on the second file. Inspect trace and back_to to see the loop.

## Three different promises

Imagine a pending message. EF asks whether delivery is possible now. AG EF asks whether delivery is still possible after every reachable history. AF asks whether every execution delivers. Each row below passed both the handwritten expectation and differential check.

| Transitions before delivery | EF | AG EF | AF |
|---|---|---|---|
| Retry forever or deliver | yes | yes | no |
| Deliver or lose payload permanently | yes | no | no |
| Deliver or fail over to a backup forced to fetch and deliver | yes | yes | yes |
| Deliver or go to backup and return, repeatedly | yes | yes | no |
| Stop immediately without delivery | no | no | no |
| Follow 64 forced steps to delivery | yes | yes | yes |

The fetch case assumes that the backup must finish. Give the backup a retry loop and the last guarantee disappears even though recovery remains possible. No fairness assumptions are applied.

## Why a direct translation failed

The [Spock reference](https://spocklang.dev/syntax.md) describes inevitably in terms of progressing paths. In the raw retry graph, the only state change delivers. Spock returned true for inevitably(goal). Native AF returned false because the self-loop can repeat forever. This control is retained as a regression test for the pinned version.

The adapter numbers reachable states, copies the initial set and adjacency table, and evaluates the Rust predicate once per state. It uses possibly, always(possibly(...)) and inevitably. In Terminal mode it preserves terminal loops too. A Boolean flips on every transition i to i and resets on transitions to another ID. Every encoded step now changes state. Projecting away the Boolean preserves edges and labels, and each original path lifts by following the bit rule. Thus the path choices needed by these three queries survive. The retry graph grew from two to four states, the chain from 65 to 66. Parallel actions collapse. No claim about action fairness, arbitrary CTL*, partial graphs or witness replay.

## Costs and scope

[Raw CSV](spock/runs.csv) contains three release runs on one Linux host. Excluding the raw control, the pooled median over 54 checks was 6.405 microseconds for native check_ctl and 103.737 milliseconds for export, file I/O, fresh Spock CLI, checking and JSON parsing. Both start after SRTL exploration. Individual short timings are noisy. These measure integration cost, including npm launcher overhead. They cannot rank the underlying search algorithms. Spock re-explores the graph and a large literal adjacency table may be expensive to compile.

The [Manyan/Z3 pilot](https://github.com/ANRGUSC/stateright-tl/tree/symbolic/integration/symbolic) checks bounded safety and includes direct transition encodings that can avoid building the graph. We did not rerun those solvers. This pilot instead checks branching properties on a complete finite graph. It independently checks temporal evaluation but shares any mistakes in SRTL exploration. It never overrides SRTL verdicts.

For a scalability experiment, translate the direct pilot's update expressions into Spock actions. Compare reachable labels and projected edges on small instances before timing larger ones. Separate cold and warm execution, measure peak memory, and replay returned paths against Rust actions. Keep native checking as the default until that comparison shows a benefit.
