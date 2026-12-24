#!/bin/sh
# From the fork root. Supply an existing checkout and one of the engines below.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
checkout=${1:?expected path to Stateright checkout}
engine=${2:?expected bfs, dfs, patterns, stack, stable, graph or link}
case "$engine" in
  bfs|dfs|patterns|stack) set -- ;;
  graph|link|stable) set -- --features temporal ;;
  *) exit 2 ;;
esac
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
# Use the artifact selected by Cargo, including an overridden target directory.
cargo build --lib --manifest-path "$checkout/Cargo.toml" "$@" --message-format=json > "$work/build.json"
rlib=$(python3 - "$work/build.json" <<'PY'
import json, sys
with open(sys.argv[1]) as f:
    files = [path for a in map(json.loads, f) if a.get('reason') == 'compiler-artifact'
             and a['target']['name'] == 'stateright' for path in a['filenames'] if path.endswith('.rlib')]
assert len(files) == 1, files
print(files[0])
PY
)
set --
if grep -q 'pub struct Specification' "$checkout/src/lib.rs"; then
    case "$engine" in
      patterns|stack) echo "$engine needs a checkout where models declare properties, see README.md" >&2; exit 2 ;;
    esac
    set -- --cfg spec
fi
if [ "$engine" = graph ] || [ "$engine" = stable ]; then set -- "$@" --cfg exact; fi
source_file=probe.rs
if [ "$engine" = patterns ] || [ "$engine" = stable ]; then source_file=agreement.rs; fi
if [ "$engine" = link ]; then source_file=link.rs; fi
if [ "$engine" = stack ]; then source_file=link.rs; set -- --cfg stack; fi
rustc --edition=2021 "$@" --extern "stateright=$rlib" -L "dependency=$(dirname "$rlib")/deps" \
  -L "dependency=$(dirname "$rlib")" "$here/$source_file" -o "$work/probe"
"$work/probe" "$engine"
