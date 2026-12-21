#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
python3 -c 'import sys, pymupdf; sys.exit("Please enable Python assertions" if not __debug__ else 0)'
mkdir -p .lake/paper
out=$(mktemp -d "$PWD/.lake/paper/build.XXXXXXXX")
echo "Building in $out"
cp docs/paper/*.tex docs/paper/*.dat docs/paper/assemble.py "$out/"
cd "$out"
for name in overview automatic_eevdf pairwise_eevdf dynamic_eevdf linux_eevdf eevdf_ams; do
    for pass in 1 2 3; do
        pdflatex -halt-on-error -interaction=nonstopmode "$name.tex" > "$name.$pass.stdout" || {
            tail -30 "$name.$pass.stdout"
            exit 1
        }
    done
    if grep -Ei 'Overfull|undefined references|undefined citations|LaTeX Warning:|Package .* Warning:' "$name.log"; then
        exit 1
    fi
    grep '^Output written' "$name.log"
done
python3 assemble.py
echo "$out/eevdf_fairness.pdf"
