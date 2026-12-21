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
d=linux/pairwise
python3 "$d/exact.py"
python3 "$d/verify.py" "$@" > "$out/replay.txt"
diff -u "$d/replay.txt" "$out/replay.txt"
python3 "$d/analyze.py" > "$out/summary.txt"
diff -u "$d/summary.txt" "$out/summary.txt"
echo 'Lean audit, migration, hierarchy, fixed charges and 48 live records passed.'
