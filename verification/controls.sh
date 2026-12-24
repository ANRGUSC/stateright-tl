#!/bin/sh
# Negative controls. Each edit to the translated kernel introduces a real defect
# that must break the proofs. Run after check.sh. Works on a copy.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
copy=$(mktemp -d)
trap 'rm -rf "$copy"' EXIT
mkdir "$copy/lean"
cd "$here/lean"
cp -r Kernel.lean Proofs.lean Proofs lakefile.toml lake-manifest.json lean-toolchain "$copy/lean/"
mkdir "$copy/lean/.lake"
ln -s "$here/lean/.lake/packages" "$copy/lean/.lake/packages"
cp -r .lake/build "$copy/lean/.lake/build"
cd "$copy/lean"
lake build >/dev/null
failed=0
while IFS='|' read -r name module from to; do
    [ -n "$name" ] || continue
    cp "$here/lean/Kernel.lean" Kernel.lean
    FROM=$from TO=$to python3 -I - <<'P'
import os
source = open("Kernel.lean").read()
old, new = (os.environ[k].replace("\\n", "\n") for k in ("FROM", "TO"))
assert source.count(old) >= 1, "pattern not found: " + old
open("Kernel.lean", "w").write(source.replace(old, new, 1))
P
    lake build Kernel >/dev/null 2>&1 || { echo "BAD   $name: mutant does not compile"; failed=1; continue; }
    if lake build "$module" >log 2>&1; then
        echo "BAD   $name: proofs still pass"; failed=1
    elif file=$(grep -o 'error: Proofs/[A-Za-z]*.lean' log | head -1 | cut -c8-) && [ -n "$file" ]; then
        echo "ok    $name: rejected by $file"
    else
        echo "BAD   $name: the build failed for another reason"; failed=1
    fi
done <"$here/controls.txt"
exit $failed
