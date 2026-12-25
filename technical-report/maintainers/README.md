# What Stateright-TL adds beyond all 11 open PRs

[Maintainer paper](stateright-maintainers.pdf) · [LaTeX source](stateright-maintainers.tex) · [Technical report, second edition](../stateright-tl-second-edition.pdf)

**The main addition is general propositional LTL over Rust states and actions.** [PR #94](https://github.com/stateright/stateright/pull/94) can already check that agreement returns after every split. The fork checks whether the splits eventually stop. It can also ask whether agreement becomes permanent on every execution where connectivity eventually stays up.

| Direct capability | All 11 open proposals | Stateright-TL |
|---|---|---|
| Cycle-aware eventuality, loop reporting, weak and strong fairness | Yes | Yes |
| Leads-to and recurrence | Yes | Yes |
| Eventual stabilization and nested state and action formulas | No | Yes |
| Reusable graph with equality checks on hash collisions | No | Yes |
| Refinement via a supplied mapping | No | Yes |
| Disk-backed temporal checking | No | Yes |
| Lean checks of selected certificates | No | Yes |
| Branching-time reachability (AG EF) | Yes | No |

The December 11, 2026 comparison credits every open proposal, including the draft. Page 4 links all 11 revisions. PR #94 contains #88, #89, #90, #91 and #93. The independent proposals cover first discovery (#92), lifetimes (#86), caching properties (#75), cloning actions (#54) and state degrees (#45). We ran #88 and #94 and inspected the other changes in source. The table compares the capabilities proposed across those branches. It assumes no combined build or extra instrumentation.

Page 2 maps the changes to the existing crate. Page 3 demonstrates the difference between recurring and permanent agreement. Page 5 shows delivery checks both approaches can run. Pages 6–8 explain the algorithms and discuss upstream integration. Appendices A–D give the measurements and limits.

## What distinguishes the checkers?

* **Agreement, Appendix A1.** [One Rust model](agreement.rs) has two configurations that differ by a single edge. With the same state observations and no Rust fairness assumptions, all 96 instances of the five PR constructors give identical verdicts on both configurations in BFS and DFS. Each yields 51 true and 45 false answers. The [raw table](patterns.csv) uses bit positions 0, 1 and 2 for Divided, Agree and Final. The fork checks recurrence and stabilization on each graph and replays the relapse cycle. [TLC](Agreement.tla) agrees on all four results. Weak fairness of Repair in TLA+ excludes infinite extra stuttering while divided. The comparison concerns direct property verdicts with fixed predicates. It leaves open encodings using monitors or changed assumptions.
* **Delivery, Table 4.** [Rust](link.rs) and [TLA+](Link.tla) agree across four fairness and property combinations. PR #94 reproduces these results with explicit silent loops and leads-to. Only Deliver enters Done from outside, so repeated delivery here means recurring Done and recurring non-Done. The fork can ask about Deliver directly, even when multiple actions have the same endpoints.
* **Eventuality, Table 3.** PRs #88 and #94 and the fork’s graph each detect all 15,440 violations among 28,672 inputs. This is common ground.

## Reproduce the comparisons

From the fork root use Rust 1.90, Python 3.12 and Java 21. Follow the [jar acquisition and SHA-256 instructions](../../validation/README.md) for TLC 2.19 (v1.7.4). Place the jar in target. The library and manifest match [608276d9](https://github.com/ANRGUSC/stateright-tl/tree/608276d91539749f53c6d44307a69eaa96807ebf). Fetch the PR history and use detached worktrees at the pinned commits.

```sh
set -eu
export TLC_JAR="$PWD/target/tla2tools.jar"
suite=technical-report/maintainers
tmp=$(mktemp -d)
base=ab8c8be9341505e0f71edbe5dd88ed275bd976a4
proposal=140376f14d4a101702139c45f8fd8d9574464a6d
stack=6805536782f94639179e271ea56934424d7a2c3f
fork=608276d91539749f53c6d44307a69eaa96807ebf
git diff --exit-code "$fork" -- Cargo.toml src
git fetch https://github.com/stateright/stateright.git refs/pull/94/head
git worktree add --detach "$tmp/base" "$base"
git worktree add --detach "$tmp/proposal" "$proposal"
git worktree add --detach "$tmp/stack" "$stack"
python3 "$suite/agreement_check.py" "$tmp/stack"
python3 "$suite/link_check.py"
sh "$suite/reproduce.sh" "$tmp/base" "$tmp/proposal" "$tmp/stack" > "$tmp/counts.csv"
diff -u "$suite/results.csv" "$tmp/counts.csv"
git worktree remove "$tmp/base"
git worktree remove "$tmp/proposal"
git worktree remove "$tmp/stack"
```

[agreement_check.py](agreement_check.py) checks the PR revision, runs the PR delivery and agreement probes, compares the matrix with the saved CSV and runs the fork and TLC on agreement. [link_check.py](link_check.py) runs the delivery checks on the fork and TLC. Both runners reject unexpected TLC output. To run the fork examples alone use `sh technical-report/maintainers/compare.sh . stable` and `sh technical-report/maintainers/compare.sh . link`.

[probe.rs](probe.rs) contains the common Rust Model and an independent fixed-point calculation for eventuality. [compare.sh](compare.sh) builds a chosen checkout and links the probe to the Cargo-selected library. The graph invocation enables the temporal feature. It also accepts later checkouts that check a `Specification`, for the engines bfs, dfs, graph, stable and link. The BFS and DFS probes request one exploration worker. The proposals also run a liveness worker.

[results.csv](results.csv) records the committed src tree, engine and counts for nine runs. The first three pairs use upstream, PR #88 and PR #94 respectively. The last three rows use the fork. Each run checks all 28,672 inputs individually against the oracle. The graph probe additionally checks every witness for a nonempty cycle, replay and goal avoidance. These counts do not measure relative performance.

## Build the paper

From this directory with TeX Live, Latin Modern, TikZ, microtype and booktabs installed, run

```sh
pdflatex -halt-on-error stateright-maintainers.tex
pdflatex -halt-on-error stateright-maintainers.tex
```
