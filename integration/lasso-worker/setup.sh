#!/bin/sh
# Build the Lasso worker from pinned sources and install it for the current user.
#
#     integration/lasso-worker/setup.sh [--build DIR] [--prefix DIR]
#
# Needs git, and either elan or, on x86-64 Linux, curl, tar and zstd to fetch the pinned Lean toolchain. Only this
# script uses the network. The installed worker needs neither Lean nor a network.
#
# --build DIR   build there and keep the results for another run, instead of a temporary directory
# --prefix DIR  install there instead of the user's data directory. Then set STATERIGHT_LASSO to the printed path.
set -eu

lasso=221eed6f68db435a6336282cb78134ffa5bc0e6b
lean=4.36.0
lean_sha256=2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb

fail() { echo "setup.sh: $*" >&2; exit 1; }
need() { command -v "$1" >/dev/null 2>&1 || fail "$1 is needed. $2"; }

build= prefix=
while [ $# -gt 0 ]; do
  case $1 in
    --build | --prefix) [ $# -gt 1 ] || fail "$1 needs a directory" ;;
    *) fail "unknown option $1" ;;
  esac
  mkdir -p "$2"
  dir=$(CDPATH= cd -- "$2" && pwd)
  if [ "$1" = --build ]; then build=$dir; else prefix=$dir; fi
  shift 2
done

here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd -- "$here"
# The Rust side computes the same digest and refuses a worker built from anything else.
digest=$(cat lean-toolchain lakefile.toml lake-manifest.json Bridge.lean Main.lean | cksum | awk '{print $1 "-" $2}')
if [ -z "$prefix" ]; then
  # As the Rust side does, ignore a relative path, which the XDG specification calls invalid.
  case ${XDG_DATA_HOME:-} in
    /*) data=$XDG_DATA_HOME ;;
    *) data=${HOME:?set HOME or use --prefix}/.local/share ;;
  esac
  prefix=$data/stateright-lasso/$digest
fi

need git "Lake fetches the pinned dependencies with it."
tmp= new=
trap '[ -z "$tmp" ] || rm -rf -- "$tmp"; [ -z "$new" ] || rm -f -- "$new"' EXIT
trap 'exit 1' HUP INT TERM
if [ -z "$build" ]; then
  tmp=$(mktemp -d)
  build=$tmp
fi
cp lean-toolchain lakefile.toml lake-manifest.json Bridge.lean Main.lean "$build/"
cat > "$build/BuildInfo.lean" <<EOF
namespace StaterightLasso
def lassoRevision : String := "$lasso"
def sourceDigest : String := "$digest"
end StaterightLasso
EOF
cd -- "$build"

# elan reads lean-toolchain, so inside this directory its lake is the pinned one. Any other lake has to match.
right() { command -v lake >/dev/null 2>&1 && lean --version 2>/dev/null | grep -q "version $lean,"; }
[ ! -d toolchain ] || PATH=$build/toolchain/bin:$PATH
if ! right; then
  [ "$(uname -s)-$(uname -m)" = Linux-x86_64 ] ||
    fail "install elan (https://github.com/leanprover/elan) and run this again. It fetches Lean $lean for this machine."
  need curl "Or install elan."
  need zstd "Or install elan."
  need sha256sum "Or install elan."
  echo "Fetching Lean $lean, about 600 MB"
  curl -fLsS "https://github.com/leanprover/lean4/releases/download/v$lean/lean-$lean-linux.tar.zst" -o lean.tar.zst
  echo "$lean_sha256  lean.tar.zst" | sha256sum -c - >/dev/null || fail "the Lean archive has the wrong checksum"
  rm -rf toolchain unpack
  mkdir unpack
  zstd -dc lean.tar.zst | tar -xf - -C unpack
  mv "unpack/lean-$lean-linux" toolchain
  rm -rf unpack lean.tar.zst
  PATH=$build/toolchain/bin:$PATH
  right || fail "the fetched Lean toolchain does not run"
fi

echo "Building the worker and checking its proofs, about 5 minutes on two cores"
lake build
# A build directory that is used again may hold other or modified sources.
for p in Lasso lentil batteries aesop; do
  rev=$(git -C ".lake/packages/$p" rev-parse HEAD)
  grep -q "\"rev\": \"$rev\"" lake-manifest.json || fail "$p is at $rev, which lake-manifest.json does not name"
  [ -z "$(git -C ".lake/packages/$p" status --porcelain)" ] || fail "the sources of $p in $build have been modified"
done
[ "$(git -C .lake/packages/Lasso rev-parse HEAD)" = "$lasso" ] || fail "Lake fetched another revision of Lasso"
cmp -s "$here/lake-manifest.json" lake-manifest.json || fail "Lake changed the manifest"

mkdir -p "$prefix/licenses"
# Install under another name first, so a worker that is running now stays intact.
new=$prefix/.stateright-lasso.$$
cp .lake/build/bin/stateright-lasso "$new"
strip "$new" 2>/dev/null || true
chmod 755 "$new"
"$new" --version
mv -f "$new" "$prefix/stateright-lasso"
new=
for p in Lasso lentil batteries aesop; do
  cp ".lake/packages/$p/LICENSE" "$prefix/licenses/$p"
done
# The worker contains Lean's runtime and, with it, GMP and others. LICENSES has their terms.
lean=$(lake env lean --print-prefix)
cp "$lean/LICENSE" "$prefix/licenses/Lean"
cp "$lean/LICENSES" "$prefix/licenses/Lean-third-party"
echo "Installed $prefix/stateright-lasso"
