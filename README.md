# Fairness in EEVDF and Linux, in Lean 4

[![Lean Action CI](https://github.com/vltanh/lean4-linux-eevdf/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/vltanh/lean4-linux-eevdf/actions/workflows/lean.yml?query=branch%3Amain)

How far can a runnable task fall behind? The [steady-state lag bound quoted in Linux 6.18.64](https://github.com/gregkh/linux/blob/v6.18.64/kernel/sched/fair.c#L753-L775) needs a qualification when a turn outlasts its slice. Taking the 2.8 ms slice as the request and the 4 ms tick as the quantum suggests a 4 ms limit. In the [scheduler replay](linux/replay/full.csv#L181), a nice-0 task sharing a CPU with 32 nice +19 peers reaches **26.21 ms of raw lag** at tick 180. On dequeue, `entity_lag()` would return 6.8 ms.

Even equal-weight workers can drift apart in total service. In the [automatic balancing model](docs/results.md#a-automatic-balancing), the load balancer repeatedly moves the worker that has to share. That worker gets **half a CPU**. Each resident gets **three quarters**. The gap grows even though both CPUs stay busy.

The Lean library also shows where the [original Earliest Eligible Virtual Deadline First (EEVDF) proof](docs/prior-work.md#where-the-deadline-argument-fails) relies on deadline order. When a client finishes early, its next request can have an earlier deadline. That client can then run again while a peer waits beyond the stated one-quantum allowance. In the [example trace](experiments/witness6.csv), a unit request due at time 24 finishes at 28. Linux uses a different renewal rule.

[Overview](docs/paper/overview.pdf) · [Collected papers](docs/paper/eevdf_fairness.pdf) · [LaTeX source](docs/paper/) · [Results and evidence](docs/results.md) · [Lean theorem index](docs/theorems.md)

![X alternates with A on CPU 0, then with B on CPU 1. Each resident runs alone during the other visit.](docs/figures/rotation.svg)

*Each bar is a 4 ms tick. In 44 ticks, X receives 22 turns and each resident receives 33. Another trip adds 11 ticks to each resident's lead over X.*

## Definitions

Let $k$ be a target's service and $b$ a peer's service over the same observation. The **least admissible ratio** is the smallest $r$ for which one constant $C$ bounds $b-rk$ over the whole family. For $r=p/q$ with $q>0$, [`Admits`](EEVDF/Defs.lean) uses the equivalent integer inequality

$$
q b \le p k + c.
$$

A **deficit** compares target service with a reference allocation. The observed runnable reference uses the workers actually ready to run at each instant. Generalized processor sharing (GPS) runs the same arrivals on a fluid server and tracks its own unfinished jobs. **Raw lag** in the fixed-tick Linux model is the integer weighted mean of virtual runtimes minus the nice-0 target's virtual runtime, before clamping.

## Results

The [Challenge](Palomar/Challenge.lean) gives the definitions and statements independently of the proofs. The [Solution](Palomar/Solution.lean) derives the following results in `EEVDFClaim`. The [result map](docs/results.md) covers the paper theorems, further Lean results, source replays and measured intervals, with assumptions for each.

| Model | Conclusion | Lean declarations |
| --- | --- | --- |
| [Common criterion](docs/results.md#the-common-test) | An upper bound at $a/d$ and repeated blocks $(dn,an)$ give the exact threshold $a/d$. | `threshold` |
| [Automatic balancing](docs/results.md#a-automatic-balancing) | Either resident has ratio $3/2$ against the mover. Fork bursts force splits of $7+6$ or $14+12$ that survive subsequent checks. Bounded local error gives ratio $7/6$. | `mobile`, `queueSplit`, `fixedQueues` |
| [Directed moves](docs/results.md#b-migration-and-hierarchy) | Complete cycles have ratio $23/20$. A gap of $1.2n$ ms is possible in $4(n^2+2n)$ ms. | `forcedMoves`, `sparse` |
| [Integer accounting](EEVDF/Pairwise.lean) | Fixed tag increments $a,d>0$ give $a/d$. In the group example either child has ratio $42105/42104$ and a sharp allowance of two ticks. Equal service has no constant allowance in the unequal examples. | `flat`, `tree`, `treeAllowance`, `equalShareFails` |
| [Changing workloads](docs/results.md#c-changing-workloads) | With equal weights, horizon $H$ and peer grants capped at $Q$, runnable deficit is at most $(H+Q)/4$, sharply. A periodic peer can add 2 ms of deficit per 8 ms while period service stays equal. | `quarter`, `sharp`, `twoReferences` |
| [Recurring lag](docs/results.md#d-recurring-lag) | Against 32 nice $+19$ peers, raw lag is 26,212,765 ns at tick 180. In every block of 2,000,000 rounds after the first, round ends realize every integer from 25,761,702 through 27,038,297 ns and no others. | `tick180`, `roundRange`, `spectrum` |
| [Early completion](docs/results.md#e-early-completion) | Under actual-use renewal a single refund can force both lag and lateness above any prescribed bound, even with arbitrarily small relative error. | `wellFormed`, `recurrence`, `deadlineCrossing`, `refund` |

## Proof outline

* [Service ratios](EEVDF/Summary.lean) follow by bounding the excess at the proposed ratio. On $n$ repeated blocks, every smaller multiplier leaves an excess linear in $n$.
* [Wake and sleep](EEVDF/Dynamic.lean) track the target's service while the peer is runnable. [Fluid estimates](EEVDF/Fluid.lean) use peak inequalities for the competing queues.
* [Round ends](EEVDF/Linux.lean) constrain the target's turn count by integer inequalities. A modular inverse produces a round for each lag independently of tie choices.
* [Early completion](EEVDF/Counterexample.lean) follows from strict eligibility and deadline comparisons. A [cutoff potential](EEVDF/Bound.lean) accounts for unused service in the replacement bounds.

Lean proves statements about integer models. The rotation assumes the visit pattern derived in [Part A](docs/paper/automatic_eevdf.pdf) for identical cores, synchronized ticks and a specified order of events. The lag spectrum requires a common starting tag, 4 ms charges and a 2.8 ms nominal slice. Continuous-time reductions and general extremal constructions are in the papers. The [C replays](linux/README.md) test selected kernel functions with supplied clocks. The archived worker counters measure finite intervals. A proof connecting the full Linux kernel to these models remains open.

## Prior work

[Meehean](https://research.cs.wisc.edu/adsl/Publications/meehean-thesis11.pdf) and [Kim, Choi and Huh](https://doi.org/10.1109/TPDS.2018.2851515) document unequal service across Linux runqueues. The examples here identify particular queue assignments and the precise ratios they support.

[Stoica et al.](https://doi.org/10.1109/REAL.1996.563725) advance the next eligibility tag by actual use. [Goddard and Tang](https://www.researchgate.net/publication/228727930_EEVDF_proportional_share_resource_allocation_revisited) discuss a failure when shares change. The forced trace keeps membership and weights fixed. [Prior work](docs/prior-work.md) explains where the deadline argument fails and compares scheduling algorithms, kernel discussions and formal precedents.

## Verification

Lean and Std are pinned at `v4.37.1`. Run from the repository root. The last command fetches digest-checked Linux sources and replays the archived experiments. [Verification guide](docs/verification.md)

```sh
sh scripts/check.sh --lean-only
lake env lake comparator --config=Palomar/comparator.json
sh scripts/check.sh
```

[Comparator configuration](Palomar/comparator.json) · [Palomar metadata](Palomar/formalization.yaml) · [Axiom dependencies](docs/audit.txt)

## Layout

```text
EEVDF/        scheduling models, service bounds and counterexamples
Palomar/      Challenge, Solution, Comparator configuration and metadata
docs/         manuscripts, figures, results, prior work and verification
scripts/      proof audit, theorem index, replay and paper builds
linux/        pinned kernel functions, replay drivers and counter archives
experiments/  request simulators, exact checks and companion measurements
```

[Library entry point](EEVDF.lean) · [Repository guide](docs/layout.md)

## Credits

The-Anh Vu-Le maintains the repository. [Development and review](docs/CREDITS.md)

## License

[Apache-2.0](LICENSE) applies unless a file specifies otherwise. The marked Linux replay sources carry GPL-2.0-only notices.
