#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
. scripts/replay-env.sh
cp experiments/*.py "$out/"
python3 -m zipfile -e experiments/data.zip "$out/"
for check in verify witness independent populations vector analyze; do
    echo "Running $check"
    (cd "$out" && python3 "$check.py") > "$out/$check.txt"
done
cat "$out/verify.txt" "$out/witness.txt" > "$out/checks.txt"
for file in checks.txt witness6.csv witness30.csv independent.txt populations.txt vector.txt; do
    diff -u "experiments/$file" "$out/$file"
done
diff -u experiments/measurements.txt "$out/analyze.txt"
echo 'All Lean declarations, exact checks, traces and archived measurements passed.'
