#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
cargo build --features temporal --example commit
target/debug/examples/commit --evidence > target/commit.json
target/debug/examples/commit --product > target/product.json
cd certification
lean --version | grep -F 'version 4.19.0,'
python3 check.py ../target/commit.json ../target/CommitProof.lean
python3 negative.py ../target/commit.json
python3 product.py ../target/product.json ../target/ProductProof.lean
