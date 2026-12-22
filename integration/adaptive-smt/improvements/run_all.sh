#!/bin/sh
# Run every full benchmark one after another on an otherwise idle machine.
# Usage, inside the Python environment: run_all.sh MALACHITE_CHECKOUT [experiment ...]
# Expect a few hours. BENCH_QUIET repeats any run that lost CPU to other processes.
set -u
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../.." && pwd)
malachite=$(cd "$1" && pwd) || exit 2
shift
[ $# -gt 0 ] || set -- baseline unbounded native planner composite extraction partition handoff
export BENCH_QUIET=1
mkdir -p "$root/target/logs"
status=0
for name in "$@"; do
    case $name in
        baseline) args="--checkout $malachite" ;;
        unbounded) args="--malachite $malachite" ;;
        *) args= ;;
    esac
    start=$(date +%s)
    # shellcheck disable=SC2086
    if (cd "$here/$name" && python3 run.py $args) >"$root/target/logs/$name.log" 2>&1; then
        verdict=ok
    else
        verdict=FAILED status=1
    fi
    echo "$name $verdict $(($(date +%s) - start))s target/logs/$name.log"
done
exit $status
