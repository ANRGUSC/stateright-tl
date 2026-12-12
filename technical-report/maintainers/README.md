# Temporal checks for Stateright

[Maintainer paper](stateright-maintainers.pdf) · [LaTeX source](stateright-maintainers.tex) · [Original research report](../stateright-tl.pdf)

The first three pages cover the value to a Stateright user and the correspondence with TLC. Pages 4–7 explain the source changes, a missed violation, acceptance and options for upstream integration. Appendices A–D record the experiments and evidence boundaries. The two papers can be read independently.

## Run the paired example

From the fork root, use Rust 1.90, Python 3.12 and Java 21. Follow the [jar acquisition and SHA-256 instructions](../../validation/README.md) for TLC 2.19 (v1.7.4). With the jar in target, run

```sh
export TLC_JAR="$PWD/target/tla2tools.jar"
python3 technical-report/maintainers/link_check.py
```

[link.rs](link.rs) and [Link.tla](Link.tla) use the same three phases, real transitions, silent completion and fairness. The Python runner checks four configurations against the expected results, rejects unexpected TLC output and prints the Rust witnesses. The Rust program checks replay, fairness and falsity. To run only the Rust example, use `sh technical-report/maintainers/compare.sh . link`.

## Reproduce Table 3

Run from a clean fork checkout with this directory present. The library and manifest are those at [608276d9](https://github.com/ANRGUSC/stateright-tl/tree/608276d91539749f53c6d44307a69eaa96807ebf). The example commands create temporary detached worktrees. Inspect any external revision before building it. If upstream has changed, use the pinned commit IDs below. The comparison never calls GitHub to open a pull request or post results.

```sh
set -eu
suite=technical-report/maintainers
tmp=$(mktemp -d)
base=ab8c8be9341505e0f71edbe5dd88ed275bd976a4
proposal=140376f14d4a101702139c45f8fd8d9574464a6d
fork=608276d91539749f53c6d44307a69eaa96807ebf
git diff --exit-code "$fork" -- Cargo.toml src
git fetch https://github.com/stateright/stateright.git refs/pull/88/head
git worktree add --detach "$tmp/base" "$base"
git worktree add --detach "$tmp/proposal" "$proposal"
sh "$suite/reproduce.sh" "$tmp/base" "$tmp/proposal" > "$tmp/counts.csv"
diff -u "$suite/results.csv" "$tmp/counts.csv"
git worktree remove "$tmp/base"
git worktree remove "$tmp/proposal"
```

[probe.rs](probe.rs) contains the single Rust Model and the independent fixed-point calculation. [compare.sh](compare.sh) builds a chosen checkout and links the probe to the Cargo-selected library. The graph invocation enables the temporal feature. The other probes request one BFS or DFS worker. The pinned [PR 88](https://github.com/stateright/stateright/pull/88) also runs a dedicated liveness worker. Each of the seven runs checks the same 28,672 inputs.

[results.csv](results.csv) records the Git tree ID of the checkout's committed src directory, engine and raw outcome counts. The first pair of rows uses upstream, the second pair uses the pinned proposal and the remaining rows use the fork. Equal discovery counts alone cannot detect offsetting errors. The probe compares each input with the oracle before counting. It additionally checks every graph witness for a nonempty cycle, replay and goal avoidance. No performance comparison between these implementations is inferred. Other PRs in the paper were reviewed as designs only.

## Build the paper

From this directory with TeX Live, Latin Modern, TikZ, microtype and booktabs installed, run

```sh
pdflatex -halt-on-error stateright-maintainers.tex
pdflatex -halt-on-error stateright-maintainers.tex
```
