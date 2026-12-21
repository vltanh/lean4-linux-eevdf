# Automatic load balancing and unequal CPU service

[Paper](../../paper/automatic_eevdf.pdf) · [TeX](../../paper/automatic_eevdf.tex) · [Lean](../../EEVDF/Automatic.lean) · [Replay results](replay.txt) · [Live results](summary.txt)

Can equal, always-runnable workers diverge in CPU time when the scheduler chooses every placement? Yes in a specified Linux stable v6.18.64 model. All workers in this study are ordinary nice-0 tasks, share a single fair group and can use every CPU. The balancing rules include the default tolerance for the stated topology.

| Workers on two CPUs | Decisions | Limiting CPU rates |
|---|---|---|
| 2, already separated | No ordinary periodic pull can reunite them | 1 each |
| 3, one always sharing | Every 22 ticks a successful retry pulls the waiting worker | 1/2 for that worker and 3/4 for each resident |
| 13, fork burst | The 7 and 6 split is accepted on every subsequent check | 1/7 and 1/6 |
| 26, fork burst | The 14 and 12 split is accepted even though 13 and 13 is feasible | 1/14 and 1/12 |

The two CPUs have homogeneous capacity, separate cores, a common last-level cache, singleton scheduling groups and threshold 117. Work at the root stays continuously runnable. The model excludes interference, throttling and asymmetry. With a 4 ms tick and 1.4 ms slice, the moving example also specifies synchronized initial idle checks, periodic ticks through warm-up, equal clock rates and the order of simultaneous tick, balance and dispatch events. The stationary examples need a burst of forks before the next check or parent switch. Subsequent balance phases are arbitrary. The paper describes all assumptions.

## Reproduce the checks

Use the Lean version in the repository, Python 3, a 64-bit GNU C toolchain and a POSIX shell. Leave assertions enabled. Run either command at the repository root.

```sh
sh linux/automatic/check.sh
sh linux/automatic/check.sh --source /path/to/linux
```

The first form downloads the required Linux files. The second reads a local v6.18.64 tree. Both check [the new source digests](sources.sha256) and [the shared replay digests](../replay/sources.sha256). No kernel module, elevated privilege or live trial is necessary. Run pdflatex on automatic_eevdf.tex from the paper directory twice to rebuild the paper.

- [verify.py](verify.py) extracts the pinned functions, checks the decay table and runs two C programs. [replay.c](replay.c) supplies a two-CPU environment to the Linux fork placement, balance group, imbalance, PELT and load functions. It also checks all 1024 initial segment positions for both stationary examples.
- [rotation.h](rotation.h) advances the balance clocks and implements the reduced scan for one waiting worker. Its successful moves follow from computed costs and budgets. It compares the normalized state at two boundaries 45056 ticks apart for each of 35 timing cases. The cases combine first success ticks 8, 10, ..., 20 with fork offsets 1.5, 1.75, 2, 2.25 and 2.5 ms. Both periodic clocks start together. The differing phases follow from the initial idle and busy periods.
- [cycle.py](cycle.py) independently computes the main case in Python using the kernel decay constants. It records identical reduced states at ticks 4394 and 49450. There are 2048 transfers between them.
- [local.c](local.c) separately feeds the predicted transfers to the extracted local EEVDF functions and checks each winner, migration eligibility, lag, placement and preemption. It does not decide which migrations happen.
- [Automatic.lean](../../EEVDF/Automatic.lean) proves the arithmetic invariants and service consequences under the reductions in the paper. The match between these reductions and the C source, the finite PELT return and realization of clock phases from boot have no Lean proof. No claim of a Linux API violation or a first observation of multiprocessor unfairness is made.

## Live trials

[observations.zip](observations.zip) contains the CSV files for five exploratory runs, twelve short runs and four long runs on one nine-vCPU Linux 6.18.64 VM. All workers inherited the same nine-CPU mask. The pilots omitted the preliminary warm-up read. The main runs used [observe.c](observe.c). The parent forks the workers then waits. Each worker samples its own clocks and scheduler counters. No affinity or scheduling settings are changed. [analyze.py](analyze.py) reports the full data including controls and corrects the ten-worker pair comparisons for read timing assuming unit-rate service clocks. [plot.py](plot.py) generates the figure coordinates.

In each main ten-worker run, eight singletons led the two workers sharing a CPU. No worker's migration count increased during the measurement interval. In the minute-long run all sixteen gaps exceeded 26.46 CPU seconds. The measurements establish finite unequal service. The VM's host load, capacity limits, scheduling domains and steal time were uncontrolled. These data do not establish the cause or reproduce the modeled three-worker cycle.

The optional command below runs a CPU-intensive workload for several minutes. Supply a new directory name. It records the main trials only. Results can depend on topology, configuration and competing work. The archived-data validator checks the specific nine-CPU configuration and observed pattern.

```sh
sh linux/automatic/live.sh /path/to/new-directory
```
