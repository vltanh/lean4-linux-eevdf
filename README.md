# Fairness in EEVDF and Linux

[Six-page overview](paper/overview.pdf) · [Collected papers and proofs](paper/eevdf_fairness.pdf) · [Lean theorem index](FORMALIZATION.md) · [Verification](#verification)

**Equal CPU weights do not ensure a bounded global service gap in the Linux 6.18.64 models studied here.** Two workers can share each queue fairly and still receive different amounts of service over time if they face different competition. The strongest examples use ordinary nice-0 workers with identical CPU masks. They require specific topology and execution conditions.

The original EEVDF request algorithm raises a separate issue. One early completion can invalidate the individual short-request guarantee under the actual-use recurrence of Stoica et al. Linux renews requests differently.

## Results and evidence

The [56-page volume](paper/eevdf_fairness.pdf) opens with the common definitions and main results. It includes all five studies with their original theorem numbers and bibliographies. Use the bookmarks to move between parts.

| Part and volume pages | Main finding | Reproduction |
|---|---|---|
| [A. Automatic balancing](paper/automatic_eevdf.pdf) · 7–15 | On two CPUs a moving worker gets 1/2 of a CPU and each resident gets 3/4. A separate fork burst leaves 14 and 12 workers on the CPUs indefinitely. | [Load tracking, EEVDF replay and unpinned data](linux/automatic/README.md) |
| [B. Migration and hierarchy](paper/pairwise_eevdf.pdf) · 16–24 | Directed moves can create 1.2 ms of difference per 12 ms. Integer group accounting can give two children one extra tick each per 126,314 ticks. | [Integer checks, migrations, groups and 48 live records](linux/pairwise/README.md) |
| [C. Changing workloads](paper/dynamic_eevdf.pdf) · 25–34 | An observed-runnable reference can accumulate a 2 ms shortfall per 8 ms while a fluid server given the same jobs has zero discrepancy at every period boundary. Sharp formulas cover finite rosters with interval caps. | [Sleep and wake replays, reference schedules and 65 trials](linux/dynamic/README.md) |
| [D. Recurring Linux lag](paper/linux_eevdf.pdf) · 35–42 | At tick 180 a nice-0 worker with 32 nice-19 peers has raw lag 26.212765 ms. The exact range after startup at round ends is 25,761,702 through 27,038,297 ns. | [Pinned functions, 360,000 ticks and 48 live trials](linux/README.md) |
| [E. Early completion](paper/eevdf_ams.pdf) · 43–56 | With three equal clients, one inaccurate announcement can cause arbitrarily large lag and lateness even as its relative error vanishes. The paper gives sharp replacements by population size and prescribed weights. | [Simulators, rational checks and 28-turn witness](experiments/README.md) |

### How to interpret the Linux results

Part A models two identical non-SMT cores in a shared-cache domain with threshold 117, periodic ticks, a single fair group and no background interference. The automatic transfer occurs every 88 ms under the specified order of tick, balancing and dispatch. The stationary examples require an initial burst. Their subsequent balancing phases are arbitrary. With only two workers already separated, this balancer cannot reproduce the directed return in Part B.

In the [unpinned ten-worker trial](linux/automatic/summary.txt), all sixteen singleton-to-sharer service gaps exceeded 26.46 CPU seconds in a minute on a nine-vCPU virtual machine. No migration counter increased in that window. This records finite unequal service. The trial does not identify the responsible kernel path, establish indefinite growth on that machine or reproduce the modeled three-worker rotation.

With arbitrary populations and CPU restrictions, elapsed time is the sharp uniform upper bound for a peer's excess service over any fixed nonnegative multiple of the target's service. No finite multiplier gives a workload-independent constant cap in that class. Part B explains why. Earlier CFS work already documented unequal service across CPUs. We make no general priority claim or claim of a Linux API violation.

### What Lean proves

Import `EEVDF` for the complete library. [Summary.lean](EEVDF/Summary.lean) uses one definition for observations of target service `k` and peer service `b`. A ratio `p/q` with `q > 0` admits a cap if `q*b - p*k` is bounded above. The theorem `EEVDF.Summary.threshold` combines a uniform upper bound with exact repeated service counts to prove the least ratio.

| Family | Least ratio | Lean theorem in EEVDF.Summary |
|---|---:|---|
| Repeating automatic visits, either resident against the moving worker | 3/2 | [mobile](EEVDF/Summary.lean#L125) |
| Stationary queues of sizes 7 and 6 or 14 and 12 with bounded local error | 7/6 | [fixedQueues](EEVDF/Summary.lean#L145) |
| Complete directed cycles, including extra equal turns | 23/20 | [forcedMoves](EEVDF/Summary.lean#L102) |
| Fixed target and peer tag increments a and d | a/d | [flat](EEVDF/Summary.lean#L59) |
| Fixed group example with alternating children and specified ties | 42105/42104 | [tree](EEVDF/Summary.lean#L81) |

At the last ratio the exact allowance is 8 ms under the stated tie rule. The module also packages the round-end spectrum, the equal-pair period counts and the original single-refund counterexample. See the [theorem index](FORMALIZATION.md) for the inputs to each proof and the [axiom log](audit.txt) for every named theorem.

The formalization covers integer scheduling models, invariants, witnesses and consequences of stated inequalities. The papers give the continuous-time arguments and general extremal constructions. The C replays exercise extracted Linux functions with supplied clocks and environment. An independent Python calculation checks the automatic load return. There is no formal refinement proof from the complete kernel to Lean.

### The original request model

For a target with share `f` announcing at most quantum `q`, let `E` bound each peer's unused service per request. Over remaining positive shares and request streams the lag suprema are as follows.

| Clients | Supremum |
|---|---|
| 2 | q max(f, 1−f) |
| 3 | max(q, f(q+E)) |
| 4 or more | q+fE |

The [example trace](experiments/witness6.csv) finishes a unit request at 28 with deadline 24. It uses equation (12) of [Stoica et al., RTSS 1996](https://doi.org/10.1109/REAL.1996.563725). The one-quantum guarantee survives when every announcement is short. Part E, Section 10 discusses earlier corrections, including Goddard and Tang, and the limits of the priority search.

## Verification

Use Lean 4.19.0 with Lake and Python 3.10 or later. The full suite also requires a 64-bit Linux host and a GNU C11 toolchain. Leave assertions enabled. Run one command at the repository root.

```sh
# Lean, the theorem index and the axiom allowlist
sh check-all.sh --lean-only

# All five studies using a local Linux stable v6.18.64 source tree
sh check-all.sh --source /absolute/path/to/linux-6.18.64

# All five studies with automatic download of the digest-checked source inputs
sh check-all.sh
```

The complete check validates the 146 named theorems in 14 modules, numerical witnesses, compiled-source replays, figures derived from data and archived measurements. No root access or new live experiments are needed. The original `sh check.sh` still runs the early-completion study and the Lean audit.

## Rebuild the volume

The [overview source](paper/overview.tex) uses AMS-LaTeX, TikZ and booktabs. The [assembly script](paper/assemble.py) uses PyMuPDF 1.26.6 and the five individual PDFs already in this repository. PyMuPDF is only needed to assemble the volume.

```sh
cd paper
for pass in 1 2 3; do pdflatex -halt-on-error -interaction=nonstopmode overview.tex; done
python3 assemble.py
```
