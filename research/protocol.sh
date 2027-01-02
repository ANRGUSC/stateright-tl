#!/bin/bash
set -eu
test ! -e examples/bench_2pc.rs
sed '/^#\[cfg(test)\]/,$d' examples/2pc.rs > examples/bench_2pc.rs
cat research/2pc_tail.rs >> examples/bench_2pc.rs
trap 'rm -f examples/bench_2pc.rs' EXIT
sed 's/upstream_bench/bench_2pc/g;s@target/ablation/@target/ablation/pc-@g' research/build.sh | bash
