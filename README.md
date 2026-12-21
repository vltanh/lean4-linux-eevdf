# Fairness bounds for Linux EEVDF and its original model

## Can the gap persist without forced migrations?

[Read the paper](paper/automatic_eevdf.pdf) · [Reproduce the calculations and measurements](linux/automatic/README.md) · [Lean proofs](EEVDF/Automatic.lean)

**Yes in a two-CPU model of Linux 6.18.64 with default balancing rules.** The original directed two-worker cycle cannot recur once the workers separate. With three equal workers, a specified timing makes the balancer pull the same worker every 88 ms. It receives half a CPU while each resident receives three quarters. A separate example leaves 26 unpinned workers split 14 and 12 indefinitely, even though 13 on each CPU is feasible.

Run `sh linux/automatic/check.sh`. In separate unpinned live trials on a nine-CPU VM, ten workers showed a gap of over 26 CPU seconds in a minute with no measured migrations. The live trials do not identify the cause or establish that the modeled moving cycle occurs on this machine.

## Can the pairwise fairness bound be unconditional?

[Read the paper](paper/pairwise_eevdf.pdf) · [Reproduce the proofs, kernel replay and 48 measurements](linux/pairwise/README.md)

**No finite additive bound holds at the nominal service ratio across arbitrary workloads.** In a Linux 6.18.64 scheduling model two continuously runnable nice-0 threads can have equal ideal rates throughout and still accumulate a difference of 1.2 ms every 12 ms. One moves between a shared CPU and an empty CPU. The difference can keep growing even as the average migration frequency tends to zero.

On one CPU, three nice-0 tasks with intended shares of one third show a separate integer rounding effect. The two children of the larger group each gain one tick every 126,314 ticks. In the specified fixed-charge tree the smallest stable multiplier is 42105/42104 and the exact cap at that ratio is 8 ms. The paper also gives the optimal multiplier for static trees and exact caps for a fixed two-entity queue.

Run `sh linux/pairwise/check.sh`. The model prescribes clock and placement events. Live measurements cover deliberate affinity changes and do not establish a long-run rate or a violation of a Linux API guarantee.

## Fairness when workloads change

[Read the paper](paper/dynamic_eevdf.pdf) · [Proofs, source replay and data](linux/dynamic/README.md)

Two equal tasks can produce a **2 ms shortfall per 8 ms** if the reference follows the runnable tasks observed on Linux. Give the ideal scheduler the same arriving jobs and the shortfall returns to zero every period in that example. The paper gives the exact worst bounds for both comparisons from pairwise service inequalities with any finite number of weights. The Linux-specific sharp examples use one fair leaf and two tasks. The 65 live runs did not reproduce the worst theoretical rate.

Run `sh linux/dynamic/check.sh` to check this study. The fixed-population study below concerns a separate transient lag mechanism.

## Recurring service lag in Linux 6.18.64

[Read the Linux paper](paper/linux_eevdf.pdf) · [Reproduce the checks](linux/README.md) · [Lean proofs](EEVDF/Linux.lean) · [Source replay](linux/replay/half.csv)

A normal-priority task can fall **26.213 ms behind** its proportional share with a 4 ms tick and a default 2.8 ms slice. The example uses 32 continuously runnable nice-19 peers on one fair runqueue. In the fixed-tick recurrence the deficit recurs. After startup the rounded raw lag at round ends takes every integer value from 25,761,702 to 27,038,297 ns. Later compensation does not impose a one-tick bound on these peaks.

The paper separates the Lean arithmetic, the compiled Linux scheduler functions and 48 live trials. It addresses an interpretation discussed [on LKML](https://lkml.iu.edu/2306.1/00434.html). The live statistics cover the observed workers only. Use `sh linux/check.sh` to verify this study.

## The 1996 model with early completion

[Read the AMS manuscript](paper/eevdf_ams.pdf) · [LaTeX](paper/eevdf_ams.tex) · [Lean index](EEVDF.lean) · [28-turn trace](experiments/witness6.csv)

Can one task fall arbitrarily far behind because another task finishes early? Yes, under the actual-use recurrence in equation (12) of [Stoica et al., RTSS 1996](https://doi.org/10.1109/REAL.1996.563725). Three equal, continuously active tasks suffice, even with arbitrarily small relative error. The affected task always asks for and consumes a single quantum. Its eighth request in the smallest illustrated trace is due at 24 and finishes at 28. All decisions are strict.

The claim concerns the paper's individual lag and lateness statements. The one-quantum guarantee when **every** announcement is short survives. Linux uses a different renewal rule. The manuscript treats overrun and the archived Linux observations separately.

### Sharp answer

Let the quantum be q, the tracked task have share f and all its requests be at most q. Let E bound unused service per peer request. For each fixed population size, optimizing over the remaining shares and request streams gives the following lag suprema.

| Clients | Supremum |
|---|---|
| 2 | q max(f, 1−f) |
| 3 | max(q, f(q+E)) |
| 4 or more | q+fE |

For a single erroneous peer of share g with all weights fixed, the leading coefficient of E is f(1−f−g)/(1−f) when there are at least three clients. For three equal weights it is 1/6. Section 5 gives exact lag and lateness suprema for arbitrary prescribed target requests with past errors. Section 8 gives the separate constant-turn formula.

[The 2000 correction by Goddard and Tang](https://www.researchgate.net/publication/228727930_EEVDF_proportional_share_resource_allocation_revisited) already challenges the timing theorem for a changing system. We found no earlier single-refund fixed-population refutation. Priority remains unconfirmed. See Section 10 for related work and the unavailable technical memorandum.

### Verify the early-completion study

Use Lean 4.19.0 with Lake and Python 3.10 or later. Lean imports only Std. No kernel changes, network access or Linux experiments are needed after installing the tools.

```sh
lake build
lake env lean Audit.lean
sh check.sh
```

The last command builds the proofs, checks the axiom inventory, and runs the Python tests in a temporary directory. It compares the outputs to all saved traces and aggregate results. Full replay may take a few minutes. See [experiments](experiments/README.md) for the data and optional replication. To typeset the paper, change into paper and run the following command three times with a standard TeX Live installation.

```sh
pdflatex -halt-on-error -interaction=nonstopmode eevdf_ams.tex
```

## Formal scope

| File in EEVDF/ | Verified content |
|---|---|
| [Automatic.lean](EEVDF/Automatic.lean) | Load estimates, fork choices, stationary splits, balance retries, periodic counts and unbounded differences |
| [Migration.lean](EEVDF/Migration.lean) | Placement, deadlines, periodic and sparse growth, alternating visits and unequal-load arithmetic |
| [Pairwise.lean](EEVDF/Pairwise.lean) | Integer tag bounds, forced counts, divergence, fixed group conversion and exact 8 ms corrected cap |
| [Dynamic.lean](EEVDF/Dynamic.lean) | Equal pair, repeated cycles, interval registers and the finite-roster runnable bound |
| [Fluid.lean](EEVDF/Fluid.lean) | GPS last-zero and maximum inequalities, finite-roster and weighted mean certificates |
| [Linux.lean](EEVDF/Linux.lean) | Fixed-tick 32-peer recurrence, exact range and supporting arithmetic for variable charges and measured service |
| [Counterexample.lean](EEVDF/Counterexample.lean) | Symbolic three-client recurrence, eligibility, unique decisions, unbounded lag and lateness with arbitrarily small relative error |
| [Pair.lean](EEVDF/Pair.lean) | Two examples of inherited lag on newly issued unit requests |
| [Bound.lean](EEVDF/Bound.lean) | List-valued cutoff potential under entry, permutation, service and selected departure. Affine and short-client inequalities |
| [Envelope.lean](EEVDF/Envelope.lean) | Historical tag maximum, current-request lag and completion inequalities |
| [Population.lean](EEVDF/Population.lean) | Two- and three-client upper bounds on peer histories after eliminating the tracked client's turns |
| [Vector.lean](EEVDF/Vector.lean) | Fixed-population accounting identity, comparison between cutoffs and elimination of the tag gap |
| [Turns.lean](EEVDF/Turns.lean) | Linear first-round lag in the separate equal-turn model |

Audit.lean prints the dependencies for 113 declarations. The [recorded audit](audit.txt) uses only standard Lean axioms. The general inequalities use integer scaling and local conditions. The mathematical reductions from continuous time and full scheduling histories to those conditions, limiting lower constructions, and general constant-turn maximum are proved in the paper. The repository contains no formal semantics for Linux C code.
