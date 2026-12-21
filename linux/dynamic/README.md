# Fairness when tasks sleep and wake

[AMS paper](../../paper/dynamic_eevdf.pdf) · [LaTeX](../../paper/dynamic_eevdf.tex) · [Pair and runnable bounds](../../EEVDF/Dynamic.lean) · [GPS and mean bounds](../../EEVDF/Fluid.lean)

The references answer different questions. One keeps the actual runnable sets fixed. The other gives an independent generalized processor sharing (GPS) server the same work arrivals and lets it decide when each queue empties.

With two equal tasks, the first deficit can grow by 2 ms per 8 ms even when both systems give the persistent task the same total by the end of every period. The second deficit is bounded by half the sum of two grant allowances under the paper's eligibility and wake conditions. No bound on grants follows from a tick setting alone.

## General theorem

On every subinterval assume peer i receives at most r_i times the target's service plus c_i. The ratio r_i may be a lower bound on its relative weight. For any finite roster and positive caps, the sharp GPS shortfall bound from these data is the sum of (1 − r_i/U)c_i, with U = 1 + sum of r_i. Theorem 4.1 gives the separate exact finite-horizon formula for observed runnable sets. Section 6 covers changing weights and intermittent targets.

Sharpness for arbitrary populations refers to the schedules satisfying the service inequalities. The Linux replay verifies selected two-task paths. Section 7 explains how to obtain interval caps and what can make them grow. This work does not certify every Linux configuration, migration, group or preemption delay.

## Reproduce

From the repository root use Lean 4.19.0, Python 3.10 or later, a 64-bit Linux host and a GNU C11 compiler. Either download the eight digest-checked source files automatically or use an existing source tree.

```sh
sh linux/dynamic/check.sh
# Offline alternative
sh linux/dynamic/check.sh --source /absolute/path/to/linux-6.18.64
```

The check does not start new live trials. It verifies the axiom audit, compiled-source replay, exact rational comparisons and archived counter summaries. The [shared build script](../replay/build.py) and [digest list](../replay/sources.sha256) pin the Linux tag. The dynamic adapter in [extra.h](extra.h) supplies flags, a single leaf and the bookkeeping hooks for the additional unmodified functions in fair.c. The C driver supplies clock readings, blocks and wakes. It performs immediate rescheduling on a pending request. Use the short README in the parent directory for the limits of the adapter.

| Program | What it checks |
|---|---|
| [verify.py](verify.py) with [run.c](run.c) | Three equality phases and nine strict cases, each for 10,000 periods. Three additional traces approach the two-job GPS bound. |
| [linear.py](linear.py) | 1,200 rational serial schedules, their maximum pairwise rises over all intervals and their matching upper certificates. |
| [gps.py](gps.py) | Builds fractional schedules and work releases, then independently simulates the GPS backlog and checks interval inequalities. All five runs reach 999/1000 of the supremum. |
| [stats.py](stats.py) | Recomputes the diagnostic for all 65 live runs from archived process counters. |

In [replay.csv](replay.csv) modes 1 and 2 give twice the runnable deficit. Mode 3 gives twice the GPS deficit. The third mode uses the fourth column for the first job size. In the first mode the replay includes an initial phase of K alone and ends at the last tick. The proof also evaluates the interval starting at the first wake. All times in this CSV are nanoseconds.

Lean verifies scaled integer inequalities, the two-task projection and finite-list upper certificates. The busy-interval reductions, general sharpness constructions and their continuous-time arguments are in the paper. No kernel or compiler verification is claimed.

## Optional live trials

On Linux as a normal nice-0 user with readable per-process schedstat and sched files, the following commands pin two ordinary processes to one allowed CPU. They consume one CPU during the run. Each design writes to a new path.

```sh
python3 linux/dynamic/live.py fresh-relative.json relative
python3 linux/dynamic/live.py fresh-pilot.json pilot
python3 linux/dynamic/live.py fresh-periodic.json periodic
```

The 24 relative-sleep trials are in [counters.json](counters.json), the exploratory sweep in [pilot.json](pilot.json) and the 24 periodic trials in [periodic.json](periodic.json). The first two predate the added periodic mode. Each record stores K first and B second, with start and end scheduling fields, then before and after triples of charged time, runqueue wait time and times run. Elapsed and counter times are in ns. The pause field is in microseconds and represents the period in periodic mode. The signal (B charged time − B wait time)/2 is a diagnostic. It does not directly measure either the kernel's internal lag or the GPS discrepancy.

To typeset the paper with AMS, TikZ and booktabs installed, run the following.

```sh
cd paper
for pass in 1 2 3; do pdflatex -halt-on-error -interaction=nonstopmode dynamic_eevdf.tex; done
```
