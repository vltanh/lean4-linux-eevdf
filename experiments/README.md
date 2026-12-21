# When EEVDF misses its fairness bound

These files accompany the [research paper](../paper/eevdf_ams.pdf). The counterexample concerns the original EEVDF recurrence in [Stoica and Abdel-Wahab](https://people.eecs.berkeley.edu/~istoica/papers/eevdf-tr-95.pdf) and [Stoica et al., IEEE RTSS 1996](https://doi.org/10.1109/REAL.1996.563725), equation (12) and section 6. The Linux measurements and model use different update rules. No claim of first publication or Linux API violation is intended.

## Recheck the results

Run the following in the directory containing this file. Python 3.10 or later with assertions enabled is sufficient. No network or system settings are needed.

```sh
python3 -m zipfile -e data.zip .
python3 verify.py
python3 witness.py
python3 independent.py
python3 populations.py
python3 vector.py
python3 analyze.py data
```

- verify.py implements a dispatch simulator, checks the analytic family, exercises the variant in which all actual requests use one unit, and tests the limiting construction with rational arithmetic. It also checks the corrected bound on 1,200 seeded workloads of 100 decisions each, and tests the separate discrete-interval theorem with both extreme choices of tie order. Finite tests supplement the proofs.
- witness.py builds request intervals in advance. It compares 861 exact schedules with the other implementation and checks 41 examples specific to the current-request bound. It regenerates witness6.csv and witness30.csv. Each row gives the state just before a dispatch. Times and lag are measured in quanta. Multiply a deadline tag by 3 for the real deadline.
- checks.txt and measurements.txt contain the saved outputs. The n15_r1 example in the note corresponds to zero-based scans 65–91. Read the increments of the first 16 processes from scans 66 to 91. The focal process comes last at each scan.
- independent.py checks the new fixed-share construction, dynamic histories, the exact peak formula and raw Linux counter summaries independently of verify.py. populations.py and vector.py use the original dispatch simulator to test the refinements for small populations and fixed vectors. Each script has a corresponding saved text output.
- The top-level check.sh runs all tests in a temporary directory and leaves the archived files unchanged. Run it from the repository root with sh check.sh.

## Linux measurements

The data directory extracted from data.zip contains all 20 one-second trials for the table. The filenames encode the other workers’ nice value and the trial number. We did a separate exploratory run to test the sampling method before this series. The series is descriptive. Measurements can depend strongly on the machine and the placement of new tasks.

Each JSON object contains the kernel release, architecture, worker CPU number, number of peers, peer nice value, setup and final scheduler fields, and records. Each record is [scan start ns, scan end ns, worker counters] relative to the parent's monotonic start time. Worker counters in order are virtual runtime in ns, cumulative CPU service in ns, switches, voluntary switches and migrations. analyze.py discards the first 20 ms, checks for monotone counters, unchanged voluntary switch and migration counts, and computes statistics as in Section 9. It checks the policy, weight, priority and slice at the two endpoints. It measures only the shares among participating workers. The sampling times are asynchronous.

For optional replication on a Linux machine with an ordinary nice-0 parent, readable /proc/PID/sched fields, GCC and at least two allowed CPUs, use a fresh output directory.

```sh
sh series.sh replication
python3 analyze.py replication
```

Each trial uses 17 single-threaded CPU workers sharing one CPU and a sampler on a different CPU. The workers have a 12-second timeout and are terminated by the sampler after the trial. No privileged scheduler settings are used. Raw logs are created exclusively. Worker terminations clean up only the sampler's own children. The tests have no hard dependency on a 4 ms tick. The illustrative fixed-turn model is intentionally separate.

## Sources

- [1996 paper text](https://www.academia.edu/112230452/A_proportional_share_resource_allocation_algorithm_for_real_time_time_shared_systems)
- [Linux documentation](https://docs.kernel.org/scheduler/sched-eevdf.html)
- [Linux stable v6.18.64 fair.c](https://github.com/gregkh/linux/blob/v6.18.64/kernel/sched/fair.c), blob fbc277c6963c5ce26ed0d29ca8fc71499eefc210. Compare entity_lag, pick_eevdf, update_deadline and update_curr. The running environment reported this release, without independent identification of its complete build configuration.
- [Earlier dynamic-system correction](https://www.researchgate.net/publication/228727930_EEVDF_proportional_share_resource_allocation_revisited)
- Additional references and scope notes appear in Section 10.
