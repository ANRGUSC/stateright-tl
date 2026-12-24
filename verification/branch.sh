#!/bin/sh
# Check the standalone fixed-point evaluator and an actual Rust export.
set -eu
cd "$(dirname "$0")/.."
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cargo run --quiet --features temporal --example ctl_certificate > "$work/Example.lean"
cd verification
lean -o "$work/BranchCTL.olean" BranchCTL.lean > "$work/audit"
cat "$work/audit"
if grep -E 'sorryAx|ofReduceBool' "$work/audit"; then exit 1; fi
LEAN_PATH="$work" lean "$work/Example.lean"
LEAN_PATH="$work" lean BranchControls.lean
(cd lean && lake env lean ../BranchAudit.lean) > "$work/star"
cat "$work/star"
if grep -E 'sorryAx|ofReduceBool' "$work/star"; then exit 1; fi
