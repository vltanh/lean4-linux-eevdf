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
d=linux/automatic
python3 "$d/verify.py" "$@" > "$out/replay.txt"
diff -u "$d/replay.txt" "$out/replay.txt"
python3 "$d/analyze.py" > "$out/summary.txt"
diff -u "$d/summary.txt" "$out/summary.txt"
python3 "$d/plot.py" "$out/summary.txt" > "$out/plot.tex"
diff -u paper/automatic_plot.tex "$out/plot.tex"
cc -O2 -Wall -Wextra -Werror "$d/observe.c" -o "$out/observe"
echo 'Lean, integer return, kernel replays, live summaries and plot verified.'
