#!/bin/sh
# Check the standalone fixed-point evaluator and an actual Rust export.
set -eu
cd "$(dirname "$0")/.."
work=$(mktemp -d)
cleanup() {
    if [ "$?" -ne 0 ]; then
        for log in audit embed worklist ctlbridge star link bad.log; do
            if [ -f "$work/$log" ]; then tail -80 "$work/$log"; fi
        done
    fi
    rm -rf "$work"
}
trap cleanup EXIT
cargo run --quiet --features temporal --example ctl_certificate > "$work/Example.lean"
cd verification
lean -o "$work/BranchCTL.olean" BranchCTL.lean > "$work/audit"
cat "$work/audit"
python3 branch_audit.py BranchCTL.lean "$work/audit"
# A missing theorem must fail even if its print command disappears too.
sed '/^#print axioms eval_spec$/d' BranchCTL.lean > "$work/BranchCTL.lean"
if python3 branch_audit.py "$work/BranchCTL.lean" "$work/audit" 2> "$work/missing"; then
    echo "missing theorem audit accepted" >&2
    exit 1
fi
grep -q 'Changed theorem inventory' "$work/missing"
LEAN_PATH="$work" lean -o "$work/BranchWorklist.olean" BranchWorklist.lean > "$work/worklist"
cat "$work/worklist"
python3 branch_audit.py BranchWorklist.lean "$work/worklist"
(cd lean && lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" lean ../CTLBridge.lean' _ "$work") > "$work/ctlbridge"
cat "$work/ctlbridge"
python3 branch_audit.py CTLBridge.lean "$work/ctlbridge"
(cd "$work" && LEAN_PATH=. lean -o Example.olean Example.lean)
LEAN_PATH="$work" lean BranchSample.lean
LEAN_PATH="$work" lean BranchControls.lean
(cd lean && lake env lean ../BranchAudit.lean) > "$work/star"
cat "$work/star"
python3 branch_audit.py BranchAudit.lean "$work/star"
LEAN_PATH="$work" lean -o "$work/BranchEmbedding.olean" BranchEmbedding.lean > "$work/embed"
cat "$work/embed"
python3 branch_audit.py BranchEmbedding.lean "$work/embed"
(cd lean && lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" lean ../BranchLink.lean' _ "$work") > "$work/link"
cat "$work/link"
python3 branch_audit.py BranchLink.lean "$work/link"
# Break the nonzero discovery rank. Require rejection at the rank obligation.
sed 's/\[1, 0\] : List Nat/[0, 0] : List Nat/' "$work/Example.lean" > "$work/Bad.lean"
if LEAN_PATH="$work" lean "$work/Bad.lean" > "$work/bad.log" 2>&1; then
    echo "corrupted rank was accepted" >&2
    exit 1
fi
grep -q checkUntil "$work/bad.log"
