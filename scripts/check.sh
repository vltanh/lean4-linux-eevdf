#!/bin/sh
set -eu
if [ "$#" = 2 ] && [ "$1" = --source ]; then
    tree=$(cd "$2" && pwd)
    set -- --source "$tree"
elif [ "$#" != 0 ] && ! { [ "$#" = 1 ] && [ "$1" = --lean-only ]; }; then
    echo "Usage: sh scripts/check.sh [--source PATH | --lean-only]" >&2
    exit 2
fi
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1
lake build
python3 scripts/check_sync.py
if [ "${1:-}" = --lean-only ]; then exit 0; fi
python3 -c 'import sys; sys.exit("Please enable Python assertions" if not __debug__ else 0)'
export EEVDF_CHECKED=1
if [ "$#" = 0 ]; then
    mkdir -p .lake/replays
    tree=$(mktemp -d "$PWD/.lake/replays/linux.XXXXXXXX")
    python3 scripts/linux_sources.py "$tree"
    set -- --source "$tree"
fi
echo 'Part A. Automatic balancing'
sh linux/automatic/check.sh "$@"
echo 'Part B. Migration and hierarchy'
sh linux/pairwise/check.sh "$@"
echo 'Part C. Changing workloads'
sh linux/dynamic/check.sh "$@"
echo 'Part D. Fixed-runqueue lag'
sh linux/check.sh "$@"
echo 'Part E. Original EEVDF and early completion'
sh experiments/check.sh
echo 'Study checks passed.'
