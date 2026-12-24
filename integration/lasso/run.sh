#!/usr/bin/env bash
set -euo pipefail
mkdir -p results
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export PATH="$HOME/.elan/bin:$PATH"
if ! command -v elan >/dev/null; then
  curl -fsSL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
fi
git init -q "$tmp/Lasso"
git -C "$tmp/Lasso" fetch -q --depth=1 https://github.com/verse-lab/Lasso.git 221eed6f68db435a6336282cb78134ffa5bc0e6b
git -C "$tmp/Lasso" checkout -q FETCH_HEAD
cp integration/lasso/Compare.lean "$tmp/Lasso/"
(
  cd "$tmp/Lasso"
  printf '\n[[lean_exe]]\nname = "compareGraphs"\nroot = "Compare"\n' >> lakefile.toml
  lake build compareGraphs
)
python3 integration/lasso/compare.py "$tmp"
