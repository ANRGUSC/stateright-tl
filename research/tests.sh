#!/bin/bash
set -eu
git diff --exit-code HEAD -- src/checker/bfs.rs
for v in parent small reserve defer; do
 git apply research/$v.patch
 trap 'git apply -R research/$v.patch' EXIT
 cargo test --locked --lib --release >target/$v.tests 2>&1
 tail -2 target/$v.tests
 git apply -R research/$v.patch
 trap - EXIT
done
