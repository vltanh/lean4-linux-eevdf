#!/bin/sh
set -eu
cd "$(dirname "$0")"
lake build
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
lake env lean Audit.lean > "$scratch/audit.txt"
diff -u audit.txt "$scratch/audit.txt"
if grep -Enw 'sorry|admit|axiom|unsafe' EEVDF.lean EEVDF/*.lean; then exit 1; fi
cp experiments/*.py "$scratch/"
python3 -m zipfile -e experiments/data.zip "$scratch/"
for check in verify witness independent populations vector analyze; do
    echo "Running $check"
    (cd "$scratch" && python3 "$check.py") > "$scratch/$check.txt"
done
cat "$scratch/verify.txt" "$scratch/witness.txt" > "$scratch/checks.txt"
for file in checks.txt witness6.csv witness30.csv independent.txt populations.txt vector.txt; do
    diff -u "experiments/$file" "$scratch/$file"
done
diff -u experiments/measurements.txt "$scratch/analyze.txt"
echo 'All Lean declarations, exact checks, traces and archived measurements passed.'
