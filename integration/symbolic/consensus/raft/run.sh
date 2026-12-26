#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
dest=${1:-target/graphs}
mkdir -p "$dest"
cargo build --release --locked
run(){
  name=raft-n$1-d$2
  if [ "$3" = fault ]; then name=$name-fault; fi
  echo "$name"
  target/release/srtl-raft-export "$1" "$2" "$3" 200000 "$dest/$name.json"
}
run 2 2 normal
run 2 2 fault
run 3 3 normal
run 3 3 fault
run 2 6 normal
run 3 5 normal
run 3 6 normal
