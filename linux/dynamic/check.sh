#!/bin/sh
set -eu
cd "$(dirname "$0")/../.."
export PYTHONDONTWRITEBYTECODE=1
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
lake build
lake env lean Audit.lean > "$out/audit.txt"
diff -u audit.txt "$out/audit.txt"
if grep -Enw 'sorry|admit|axiom|unsafe' EEVDF.lean EEVDF/*.lean; then exit 1; fi
d=linux/dynamic
python3 "$d/verify.py" "$@" > "$out/replay.csv"
diff -u "$d/replay.csv" "$out/replay.csv"
for part in linear gps stats
do
    python3 "$d/$part.py" > "$out/$part.txt"
    diff -u "$d/$part.txt" "$out/$part.txt"
done
echo 'Lean audit, sleep and wake replay, weighted comparisons and live summaries passed.'
