#!/bin/sh
# Translate src/temporal/kernel.rs to verification/lean/Kernel.lean.
# With --check, fail if the committed translation differs from a fresh one.
# The tools are pinned by version and digest. Charon installs its own Rust
# nightly through rustup.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
tag=nightly-2026.12.24-e70d34e
sum=f23699501b10209661fd5f21882d1d51f474cb82cee581a7829e5e7ebeff2607
tools=${AENEAS_DIR:-$here/.tools/$tag}
if [ ! -x "$tools/aeneas" ]; then
    mkdir -p "$tools"
    curl -fLsS -o "$tools/aeneas.tar.gz" \
        "https://github.com/AeneasVerif/aeneas/releases/download/$tag/aeneas-linux-x86_64.tar.gz"
    echo "$sum  $tools/aeneas.tar.gz" | sha256sum -c -
    tar -xzf "$tools/aeneas.tar.gz" -C "$tools"
    rm "$tools/aeneas.tar.gz"
fi
test "$("$tools/aeneas" -version)" = "aeneas $tag"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
(cd "$here/extract" && cargo clean -q && "$tools/charon" cargo --preset=aeneas --dest-file="$out/kernel.llbc")
"$tools/aeneas" -backend lean -loops-to-rec -warnings-as-errors -no-progress-bar \
    -dest "$out" "$out/kernel.llbc"
if [ "${1:-}" = --check ]; then
    diff -u "$here/lean/Kernel.lean" "$out/Kernel.lean" || {
        echo "Kernel.lean is stale. Run verification/extract.sh and recheck the proofs." >&2
        exit 1
    }
    echo "Kernel.lean matches src/temporal/kernel.rs."
else
    cp "$out/Kernel.lean" "$here/lean/Kernel.lean"
fi
