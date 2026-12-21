#!/bin/sh
set -eu
cd "$(dirname "$0")/../.."
. scripts/replay-env.sh
d=linux/dynamic
python3 "$d/verify.py" "$@" > "$out/replay.csv"
diff -u "$d/replay.csv" "$out/replay.csv"
for part in linear gps stats
do
    python3 "$d/$part.py" > "$out/$part.txt"
    diff -u "$d/$part.txt" "$out/$part.txt"
done
echo 'Lean audit, sleep and wake replay, weighted comparisons and live summaries passed.'
