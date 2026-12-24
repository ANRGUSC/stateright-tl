#!/bin/sh
# Use the installed worker from a new crate, the way a user would: no Lean, no network, a path with a space.
set -eu
root=$(CDPATH= cd -- "$(dirname -- "$0")/../.." && pwd)
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
crate="$tmp/my crate"
mkdir -p "$crate/src"
cat > "$crate/Cargo.toml" <<EOF
[package]
name = "downstream"
version = "0.1.0"
edition = "2024"
[dependencies]
stateright = { path = "$root", features = ["temporal-lasso"] }
serde_json = "1"
EOF
# The example is an ordinary client of the crate.
cp "$root/examples/backends.rs" "$crate/src/main.rs"
echo 'pico-args = "0.5"' >> "$crate/Cargo.toml"
cd -- "$crate"
cargo build --quiet --target-dir "$tmp/target"
bin=$tmp/target/debug/downstream

# In a namespace without network interfaces if the system allows it, and with a PATH that has no Lean.
offline() { env -i HOME="$HOME" PATH=/usr/bin:/bin "$@"; }
if unshare --user --net true 2>/dev/null; then
  offline() { env -i HOME="$HOME" PATH=/usr/bin:/bin unshare --user --net "$@"; }
elif sudo -n unshare --net true 2>/dev/null; then
  offline() { sudo -n env -i HOME="$HOME" PATH=/usr/bin:/bin unshare --net "$@"; }
else
  echo "note: cannot take the network away here"
fi
expect() {
  code=$1
  shift
  got=0
  offline "$bin" "$@" || got=$?
  [ "$got" = "$code" ] || { echo "expected exit code $code from $*, got $got" >&2; exit 1; }
}
for backend in rust lasso both; do
  expect 1 --backend $backend --fairness weak
  expect 0 --backend $backend --fairness strong
done
expect 1 --backend both --json > "$tmp/report.json"
python3 - "$tmp/report.json" <<'EOF'
import json, sys
r = json.load(open(sys.argv[1]))
assert r["report"]["consensus"] == "Agree" and r["report"]["lasso"]["replayed"]
assert r["trace"]["schema"] == "stateright.trace/1"
EOF
# Without its worker Lasso gives no answer, and Rust does not stand in for it.
offline() { env -i HOME="$tmp" PATH=/usr/bin:/bin "$@"; }
expect 1 --backend rust
expect 2 --backend lasso
expect 2 --backend both
echo "downstream crate: ok"
