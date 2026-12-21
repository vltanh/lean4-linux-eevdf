# Source from the repository root before running an individual study.
if [ "${EEVDF_CHECKED:-}" != 1 ]; then
    sh scripts/check.sh --lean-only
fi
export PYTHONDONTWRITEBYTECODE=1
python3 -c 'import sys; sys.exit("Please enable Python assertions" if not __debug__ else 0)'
mkdir -p .lake/replays
out=$(mktemp -d "$PWD/.lake/replays/run.XXXXXXXX")
export TMPDIR="$out"
