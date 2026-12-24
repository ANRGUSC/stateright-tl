#!/bin/sh
# Recheck everything from a clean checkout. Needs rustup, curl, git and a Lean
# toolchain (lake) matching verification/lean/lean-toolchain, or elan.
#   verification/check.sh             translate, compare, build and audit
#   verification/check.sh --proofs    skip the translation
# Set FETCH_MATHLIB=1 to download compiled Mathlib files instead of building them.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
[ "${1:-}" = --proofs ] || "$here/extract.sh" --check

# The crate must compile the very file that was translated, unconditionally
# within the temporal module, and call it.
python3 -I "$here/shipped.py" "$here/../src/temporal/mod.rs"
grep -q 'path = "../../../src/temporal/kernel.rs"' "$here/extract/src/lib.rs"
grep -q 'kernel::check(' "$here/../src/temporal/lower.rs"
if grep -nE 'cfg|unsafe|extern|include|macro_rules|debug_assert|#\[' "$here/../src/temporal/kernel.rs"; then
    echo "The kernel must not use the constructs above." >&2
    exit 1
fi

cd "$here/lean"
if grep -nwE 'sorry|admit|native_decide|axiom|opaque|unsafe|implemented_by|extern|partial|ofReduceBool|skipKernelTC|addDecl|run_cmd|run_elab|run_meta|elab|elab_rules|initialize|unseal|csimp' \
    Kernel.lean Proofs.lean Proofs/*.lean | grep -v '^Proofs/Audit.lean:'; then
    echo "The proofs must not use the constructs above." >&2
    exit 1
fi
[ -z "${FETCH_MATHLIB:-}" ] || lake exe cache get
lake build
# Recheck the compiled proofs with Lean's kernel alone. One at a time, since
# leanchecker 4.36.0 crashes on all of them together.
for module in Kernel $(ls Proofs/*.lean | grep -v Audit | sed 's/\.lean$//' | tr / .); do
    lake env leanchecker "$module"
done
lake env lean Proofs/Audit.lean >audit.actual
diff -u audit.expected audit.actual
rm audit.actual
echo "All theorems checked."
