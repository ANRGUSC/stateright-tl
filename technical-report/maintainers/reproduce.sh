#!/bin/sh
# Run the same Rust Model against four existing source checkouts.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
base=${1:?supply the 0.31.0 checkout}
pr=${2:?supply the PR 88 checkout}
stack=${3:?supply the PR 94 checkout}
fork="$here/../.."
run() {
    line=$(sh "$here/compare.sh" "$1" "$2")
    printf '%s,%s\n' "$(git -C "$1" rev-parse HEAD:src)" "$line"
}
echo 'src_tree,engine,oracle_holds,oracle_violations,detected,missed,false_alarms'
for tree in "$base" "$pr" "$stack" "$fork"; do
    run "$tree" bfs
    run "$tree" dfs
done
run "$fork" graph
