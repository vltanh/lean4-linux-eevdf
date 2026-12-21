# Linux EEVDF with default slices

[Paper](../docs/paper/linux_eevdf.pdf) · [LaTeX](../docs/paper/linux_eevdf.tex) · [Lean](../EEVDF/Linux.lean) · [180-tick witness](replay/half.csv) · [Live interval](measurements/certificate.txt)

At the 180th 4 ms tick, one nice-0 task sharing a CPU with 32 nice +19 peers has received 464 ms. Its entitlement is 720 × 1024/1504 ms. The difference is 26.212766 ms to the nearest nanosecond. The raw lag read from the updated mean is 26.212765 ms, while the clamped return of `entity_lag` is 6.8 ms.

The [comment above `entity_lag()`](https://github.com/gregkh/linux/blob/v6.18.64/kernel/sched/fair.c#L753-L775) gives a steady-state upper bound of $\max(r_{\max},q)$. Reading these parameters as the common 2.8 ms slice and the 4 ms tick gives 4 ms. The trace exceeds that value with fixed weights and no arrivals or departures. Each turn runs past its nominal slice, the case discussed [on LKML in June 2023](https://lkml.iu.edu/2306.1/00434.html).

The clamp limits how much lag a task carries away at dequeue. Even twice that limit, 13.6 ms, falls below the raw lag in the trace. This tests one reading of the [comment above `avg_vruntime()`](https://github.com/gregkh/linux/blob/v6.18.64/kernel/sched/fair.c#L703-L715). The result concerns transient service in a fixed single-leaf execution. It does not establish a permanent loss of CPU share or an application latency guarantee.

## Verify the results

Use a 64-bit Linux host with Python 3.10 or later, a GNU C11 compiler, Lean 4.37.1 and Lake. Run at the repository root. No custom kernel, root privileges, extra Python packages or new live trials are needed. The first command fetches the files in [sources.sha256](replay/sources.sha256) from [Linux stable v6.18.64](https://github.com/gregkh/linux/tree/v6.18.64). The alternative command uses a local tree with the same file digests.

```sh
sh linux/check.sh
# Offline alternative with the Lean toolchain installed
sh linux/check.sh --source /absolute/path/to/linux-6.18.64
```

The check builds the proofs, compares the Lean axiom inventory, compiles the pinned scheduler functions in temporary directories, checks the archived tick traces, enumerates the round-end values, recomputes the measurement tables and verifies the interval certificate and figure data.

| Evidence | Coverage |
|---|---|
| [Linux.lean](../EEVDF/Linux.lean) | Reduced 32-peer arithmetic, both initial conventions, arbitrary legal ties, progress, bounds, tick 180 and exact range in every block of 2,000,000 subsequent rounds. The variable-charge and live interval results have separate arithmetic lemmas. |
| [build.py](replay/build.py), [adapter.h](replay/adapter.h), [run.c](replay/run.c) | The kernel's selection, tree, runtime, deadline, protection and mean calculations in a userspace driver. It supplies the clock, fixed runnable tasks, minimal structures and scheduling context. |
| [verify.py](replay/verify.py), [result.txt](replay/result.txt) | Direct Python scan and arithmetic checks for the 250 Hz runs with 12,000 ticks each, including equal priorities, jitter, half and full initial deadlines. |
| [tickverify.py](replay/tickverify.py), [rates.txt](replay/rates.txt) | Traces of 12,000 ticks at 100, 300 and 1000 Hz. The 1000 Hz witness includes ticks without a new pick. |
| [spectrum.py](replay/spectrum.py) | Enumerates one full period of the round-end inequality independently of the modular inverse used in Lean. |
| [check.py](measurements/check.py), [certificate.py](measurements/certificate.py) | Per-process accounting for the original and validation trials. The certificate checks a selected service interval and compares a moving-window search with exhaustive enumeration. |

The proofs make no assumption that a specific host reproduces exact injected clock times. The reduction from C, the general-weight proof and the dispersed-start proposition are in the paper. The live counter reads do not reveal the full runqueue or the cause of each spike.

## Optional replication on a running kernel

On a machine with at least two allowed CPUs and readable scheduling counters, run as a normal nice-0 user. The sampler pins itself to one CPU and up to 49 CPU-bound workers to a second CPU. The main and validation designs allow three seconds per trial plus setup. The output paths must be new.

```sh
python3 linux/measurements/run.py fresh.zip
python3 linux/measurements/run.py extra.zip --validation
python3 linux/measurements/check.py fresh.zip fresh.csv
python3 linux/measurements/check.py extra.zip extra.csv
```

The checker asserts the archived kernel release, architecture, 250 Hz configuration, slice, weights and policy. Hosts with different metadata or missing /proc/config.gz may need a separate analysis. See [the sampler](../experiments/measure.py) for the scan format. Each record contains start and end times relative to sampling onset and one vector per worker, focal worker last. Vectors store virtual runtime and accounted service in nanoseconds, then total switches, voluntary switches and migrations. The peak tables omit the first 500 ms. The separate filtered interval search starts at 20 ms and limits each peer's cumulative increase to 4.5 ms.

See the [typesetting instructions](../docs/verification.md#manuscripts).
