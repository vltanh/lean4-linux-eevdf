#!/bin/sh
set -eu
gcc -O2 -std=c11 -Wall -Wextra worker.c -o worker
dest=${1:-replication}
mkdir -p "$dest"
for round in 1 2 3 4 5; do
  for nice in 0 10 15 19; do
    python3 measure.py "$dest/n${nice}_r${round}.json" 16 "$nice" 1.0
  done
done
