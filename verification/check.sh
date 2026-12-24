#!/bin/sh
# Recheck everything from a clean checkout. Needs rustup, curl, git and a Lean
# toolchain (lake) matching verification/lean/lean-toolchain, or elan.
#   verification/check.sh             translate, compare, build and audit
#   verification/check.sh --proofs    skip the translation
# Set FETCH_MATHLIB=1 to download compiled Mathlib files instead of building them.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
[ "${1:-}" = --proofs ] || "$here/extract.sh" --check

# The crate must compile the very file that was translated, and call it.
python3 -I "$here/shipped.py" "$here/.."
grep -q 'path = "../../../src/temporal/kernel.rs"' "$here/extract/src/lib.rs"
if grep -nE 'cfg|unsafe|extern|include|macro_rules|debug_assert|#\[' "$here/../src/temporal/kernel.rs" "$here"/../src/temporal/*_step.rs "$here/../src/temporal/roots.rs"; then
    echo "The kernel must not use the constructs above." >&2
    exit 1
fi

cd "$here/lean"
files=$(find . -name .lake -prune -o -name '*.lean' -print | sed 's,^\./,,' | sort)
banned='sorry|admit|native_decide|axiom|opaque|unsafe|implemented_by|extern|partial|ofReduceBool|skipKernelTC'
banned="$banned|addDecl|run_cmd|run_elab|run_meta|elab|elab_rules|initialize|unseal|csimp|instance|notation|infix|infixl"
banned="$banned|infixr|postfix|macro|macro_rules|syntax|app_unexpander|unexpand|delab|app_delab|simproc"
# Basic.lean gives default values, and Numbering.lean names a tactic.
if grep -nwE "$banned" $files | grep -v -e '^Proofs/Basic.lean:[0-9]*:instance.* : Inhabited ' \
    -e '^Proofs/Numbering.lean:[0-9]*:macro "nomega" : tactic =>$'; then
    echo "The proofs must not use the constructs above." >&2
    exit 1
fi
[ -z "${FETCH_MATHLIB:-}" ] || lake exe cache get
lake build
# Recheck the compiled proofs with Lean's kernel alone. One at a time, since
# leanchecker 4.36.0 crashes on all of them together. To it, "Proofs" means all.
test "$(cat Proofs.lean)" = "import Proofs.Sanity"
for module in $(echo "$files" | grep -vx -e Proofs.lean -e Proofs/Audit.lean | sed 's/\.lean$//' | tr / .); do
    lake env leanchecker "$module"
done
lake env lean Proofs/Audit.lean >audit.actual
diff -u audit.expected audit.actual
rm audit.actual
echo "All theorems checked."
