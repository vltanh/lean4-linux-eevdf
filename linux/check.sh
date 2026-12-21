#!/bin/sh
# Run from any directory. Give --source an absolute path to Linux v6.18.64.
set -eu
cd "$(dirname "$0")/.."
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export PYTHONDONTWRITEBYTECODE=1
lake build
lake env lean Audit.lean > "$out/audit.txt"
diff -u audit.txt "$out/audit.txt"
python3 linux/replay/verify.py "$@" > "$out/result.txt"
diff -u linux/replay/result.txt "$out/result.txt"
python3 linux/replay/tickverify.py "$@" > "$out/rates.txt"
diff -u linux/replay/rates.txt "$out/rates.txt"
python3 linux/replay/spectrum.py > "$out/spectrum.txt"
diff -u linux/replay/spectrum.txt "$out/spectrum.txt"
for pair in trials:summary validation:validation
do
    input="linux/measurements/${pair%:*}.zip"
    csv="${pair#*:}.csv"
    python3 linux/measurements/check.py "$input" "$out/$csv"
    diff -u "linux/measurements/$csv" "$out/$csv"
done
python3 linux/measurements/certificate.py > "$out/certificate.txt"
diff -u linux/measurements/certificate.txt "$out/certificate.txt"
mkdir "$out/paper" "$out/linux" "$out/linux/replay"
cp paper/trace.py "$out/paper/"
cp linux/replay/full.csv "$out/linux/replay/"
python3 "$out/paper/trace.py"
diff -u paper/linux_trace.dat "$out/paper/linux_trace.dat"
echo 'Lean audit, 360000 scheduler ticks, 48 trials, interval certificate and figure passed.'
