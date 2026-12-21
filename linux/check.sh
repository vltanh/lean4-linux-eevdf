#!/bin/sh
# Run from any directory. Give --source an absolute path to Linux v6.18.64.
set -eu
cd "$(dirname "$0")/.."
. scripts/replay-env.sh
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
mkdir -p "$out/docs/paper" "$out/linux/replay"
cp docs/paper/trace.py "$out/docs/paper/"
cp linux/replay/full.csv "$out/linux/replay/"
python3 "$out/docs/paper/trace.py"
diff -u docs/paper/linux_trace.dat "$out/docs/paper/linux_trace.dat"
echo 'Lean audit, scheduler ticks, archived trials, interval certificate and figure passed.'
