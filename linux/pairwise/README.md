# Pairwise service under migration and hierarchy

[AMS manuscript](../../paper/pairwise_eevdf.pdf) · [TeX](../../paper/pairwise_eevdf.tex) · [Migration](../../EEVDF/Migration.lean) · [Pairwise counts](../../EEVDF/Pairwise.lean)

For two continuously busy threads let the measured difference be service to B minus r times service to K. A fixed additive bound for every interval is impossible at the nominal ratio even under the simple cases below. Arbitrary other loads and affinities also rule out every fixed finite multiplier. These are unwrapped scheduling recurrences with stated charge and dispatch conditions.

| Setting | Comparison | Outcome |
|---|---|---|
| Two equal nice-0 tasks with equal ideal rates, B moves | r = 1 | B gets 9.2 ms against 8 ms per 12 ms period. Inserting pairs of shared ticks makes average move frequency tend to zero with unbounded gap. |
| Aligned alternating shared visits and equal service elsewhere | r = 1 | Exact cap of one tick per visit |
| Two fixed advances a and b per tick | r = a/b | Smallest stable multiplier. At a fixed tie winner the exact cap in ticks is (a+b−gcd(a,b))/b. |
| Group weights 4750 and 9500 with one and two nice-0 children | r = 1 | Each child of the larger group gains 4 ms against the singleton per 505.256 seconds. |
| Same tree with corrected ratio and cyclic order | r = 42105/42104 | Exact 8 ms cap for either child against the singleton |

## Reproduction

From the repository root use Lean 4 from lean-toolchain, Python 3, a 64-bit GNU C toolchain and a POSIX shell. Run with Python and C assertions enabled.

```sh
sh linux/pairwise/check.sh
# With a local Linux stable v6.18.64 source tree
sh linux/pairwise/check.sh --source /path/to/linux
```

The default downloads the eight files named in [sources.sha256](../replay/sources.sha256). Both modes check hashes. No root privileges, modules or live measurements are needed. To compile the paper use pdflatex twice from paper/.

- [verify.py](verify.py) compiles selected kernel functions with [build.py](../replay/build.py) and checks [replay.txt](replay.txt) using independent integer formulas. The C driver asserts local decisions. Its m and s modes prescribe repeated and sparse moves, a checks aligned visits, h checks group counts, f uses one charge per tick and t splits one thread's charge. The table at the top gives all 40 nice settings. A zero split means the fast path is exact.
- [exact.py](exact.py) directly enumerates deterministic schedules with both tie conventions. It checks 8,192 pair caps and 73,728 bounds for children, including equality in 53,388 coprime cases.
- [analyze.py](analyze.py) reads [observations.zip](observations.zip). It checks both workers' weights, policies, slices, voluntary switches and migration counts, then recomputes [summary.txt](summary.txt). All gaps and joint read durations are in ms. The checkpoint columns give cumulative medians at 25%, 50% and 75% of elapsed time.
- The Lean audit includes the gap, counts, divergence, deadline arithmetic, sparse construction, alternating visits, group example and sharp corrected group bound. The full tree, residue argument and ties to Linux source are proved on paper. The project has no formal model of the whole kernel.

## Scope of the replay

[run.c](run.c) uses the kernel's integer charges, red-black tree, placement, tick, wakeup preemption and selection functions. The driver starts from full deadlines, 4 ms ticks and a 2.8 ms base slice. The harness supplies clocks, task links, rescheduling and a static load model. The transfer calls the entity operations for non-sleep dequeue, relative deadline, enqueue and affinity save and restore. It idealizes migration synchronization and stopper service. It does not execute system calls, real locks, a load balancer, quota logic or a full PELT update. The two group queues are local to a single CPU. The equal contribution terms in the group load calculation cancel. The experiment does not require cgroup writes.

## Optional live runs

The two archived experiments used one x86-64 Linux 6.18.64 environment. To make new records choose fresh filenames. The observation script binds only its own processes, needs at least three allowed logical CPUs for the short runs and seven for follow-up, and expects Linux per-task scheduling statistics.

```sh
python3 linux/pairwise/observe.py fresh.json
python3 linux/pairwise/analyze.py fresh.json 2
python3 linux/pairwise/observe.py follow.json --follow
python3 linux/pairwise/analyze.py follow.json 8
```

The archived short runs used an 8 s child safety alarm. The combined driver uses 16 s to accommodate the longer trials. The two controllers are the same apart from the duration, CPU pairs and mode order specified in the driver. The 3 ms follow-up was selected after the initial sweep. Other participants, virtualization, interrupts, the timing of accounting and affinity overhead were uncontrolled. The live observations do not identify a causal mechanism or establish an asymptotic rate. See the paper for the full table, including conditions in which the sign reversed.
