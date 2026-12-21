#!/bin/sh
# Use the existing study checks unchanged, including their own audit replay.
set -eu
if [ "$#" = 2 ] && [ "$1" = --source ]; then
    tree=$(cd "$2" && pwd)
    set -- --source "$tree"
elif [ "$#" != 0 ] && ! { [ "$#" = 1 ] && [ "$1" = --lean-only ]; }; then
    echo "Usage: sh check-all.sh [--source PATH | --lean-only]" >&2
    exit 2
fi
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
if grep -Enw 'sorry|admit|axiom|unsafe' EEVDF.lean EEVDF/*.lean; then exit 1; fi
python3 tools/audit.py
if [ "${1:-}" = --lean-only ]; then exit 0; fi
python3 -c 'import sys; sys.exit("Please enable Python assertions" if not __debug__ else 0)'
echo 'Part A. Automatic balancing'
sh linux/automatic/check.sh "$@"
echo 'Part B. Migration and hierarchy'
sh linux/pairwise/check.sh "$@"
echo 'Part C. Changing workloads'
sh linux/dynamic/check.sh "$@"
echo 'Part D. Fixed-runqueue lag'
sh linux/check.sh "$@"
echo 'Part E. Original EEVDF and early completion'
sh check.sh
echo 'All five studies passed.'
