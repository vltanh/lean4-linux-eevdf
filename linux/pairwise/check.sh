#!/bin/sh
set -eu
cd "$(dirname "$0")/../.."
. scripts/replay-env.sh
d=linux/pairwise
python3 "$d/exact.py"
python3 "$d/verify.py" "$@" > "$out/replay.txt"
diff -u "$d/replay.txt" "$out/replay.txt"
python3 "$d/analyze.py" > "$out/summary.txt"
diff -u "$d/summary.txt" "$out/summary.txt"
echo 'Lean audit, migration, hierarchy, fixed charges and archived records passed.'
