#!/bin/bash
set -eu
git diff --exit-code HEAD -- src/checker/bfs.rs
mkdir -p target/ablation
for variant in base defer small reserve parent; do
 if [ "$variant" != base ]; then
  git apply research/$variant.patch
  trap 'git apply -R research/$variant.patch' EXIT
 fi
 cargo build --release --locked --example upstream_bench
 cp target/release/examples/upstream_bench target/ablation/$variant
 if [ "$variant" != base ]; then
  git apply -R research/$variant.patch
  trap - EXIT
 fi
done
