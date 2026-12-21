"""Prepare the full-deadline plot from the saved C output."""

import csv
from pathlib import Path

base = Path(__file__).resolve().parent
with (
    (base.parents[1] / "linux/replay/full.csv").open() as r,
    (base / "linux_trace.dat").open("w") as w,
):
    w.write("0 0\n")
    for row in csv.DictReader(r):
        w.write(f"{int(row['turn']) * 4} {-int(row['key_ns']) / 1e6:.6f}\n")
