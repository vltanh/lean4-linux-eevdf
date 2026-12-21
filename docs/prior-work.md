# Prior work on EEVDF and proportional sharing

[Results](results.md) · [Manuscripts](paper/) · [Formal statements](../Palomar/Challenge.lean)

The closest precedents depend on what stays fixed. A job may take less service than it announced. A worker may change queues. A peer may finish earlier on the measured server than on its ideal reference. Each changes a different comparison.

| Question | Closest precedent | What the result here measures |
| --- | --- | --- |
| Can local fairness coexist with persistent unequal service? | Meehean, Ok et al., Kim et al. on distributed CFS | Rates and least multipliers for explicit migrations and stationary splits |
| How does rounding affect long-run shares? | Waldspurger and Weihl on fixed-point strides, Bennett and Zhang on hierarchical service | The exact rate for the implemented advances and the interval allowance at that rate |
| Can a scheduler fall behind a fluid reference? | Parekh and Gallager, Bennett and Zhang, Caprita et al. | The difference between sharing among observed runnable tasks and replaying the same arrivals in a separate fluid queue |
| How large can the Linux lag be? | Discussions of overshoot, the virtual-time origin, placement and clamping | The integer mean minus the nice-0 tag at peer round ends under specified charges |
| Can EEVDF miss an individual guarantee? | Stoica et al., Goddard and Tang | One inaccurate peer request at constant weights and membership |
| What has been machine checked? | Prosa and the Rocq scheduler models of Fatima et al. | Quantitative results for the integer recurrences in [Defs.lean](../EEVDF/Defs.lean) |

## Sharing a processor and sharing a link

[Parekh and Gallager (1993)](https://doi.org/10.1109/90.234856) use generalized processor sharing (GPS) as a fluid reference and study packet service relative to it. In GPS each flow with unfinished work receives service in proportion to its weight. [Bennett and Zhang (1996), WF²Q](https://www.cs.cornell.edu/courses/cs619/2004fa/documents/wf2q.pdf) restrict the choice to packets that could have started in GPS and use virtual finish order among those candidates. A known packet length supplies both the scheduling charge and the work that must be sent.

Part C illustrates why the identity of the backlogged set matters. Release a 4 ms job every 8 ms beside a persistent equal-weight target. If each job runs immediately to completion, its observed runnable lifetime is 4 ms. Under GPS it is 8 ms. Integrating shares over the observed lifetimes credits the target with 6 ms per period. Replaying the arrivals in GPS credits it with 4 ms. The gap between the references accumulates even when actual and GPS service agree at every period boundary. The [finite-roster bounds](results.md#c-changing-workloads) use explicit interval inequalities and take the supremum over schedules satisfying them.

The CPU literature addresses feasibility as well as rounding. [Chandra, Adler, Goyal and Shenoy (OSDI 2000)](https://www.usenix.org/conference/osdi-2000/presentation/surplus-fair-scheduling-proportional-share-cpu-scheduling-algorith) study weights that imply infeasible allocations on multiprocessors and propose surplus fair scheduling. [Caprita et al. (USENIX 2005)](https://www.usenix.org/legacy/publications/library/proceedings/usenix05/tech/general/full_papers/caprita/caprita_html/index.html) give GPS-relative fairness bounds for Group Ratio Round-Robin and develop weight adjustment and multiprocessor accounting. In Part A equal global rates are feasible. Which worker repeatedly shares a CPU determines the observed rates.

[Tijdeman (1980)](https://doi.org/10.1016/0012-365X(80)90269-1) studies discrepancy in assigning successive slots in fixed proportions. [Baruah et al. (1997)](https://doi.org/10.1016/S0020-0190(97)00149-X) extend this scheduling question to a changing set of tasks. A unit slot has a known cost. In Part E the server still grants unit quanta, but one announcement can cover many quanta and the client may finish early.

## Integer advances and hierarchical scheduling

[Waldspurger and Weihl (1995)](https://people.eecs.berkeley.edu/~prabal/teaching/resources/eecs582/waldspurger95stride.pdf) select a client with minimum pass value, then increase its pass by a stride inversely proportional to its ticket allocation. They study pairwise allocation error, describe fixed-point strides and develop a hierarchical scheduler. For a pair that remains busy, this minimum-pass rule is the recurrence in [Pairwise.Turns](../EEVDF/Defs.lean).

The distinction in [Part B](paper/pairwise_eevdf.pdf) is between the nominal weight ratio and the ratio of the actual integer advances. If those advances are $a$ and $d$, each return after $a+d$ turns grants $d$ turns to the target and $a$ to the peer. Even a small signed error relative to the nominal ratio repeats at every return. The fixed-tie formula uses residues to determine the best additive allowance for arbitrary observation intervals.

[Bennett and Zhang (SIGCOMM 1996)](https://conferences.sigcomm.org/sigcomm/1996/papers/bennett.pdf) analyze how fairness and delay bounds for packet schedulers compose in a hierarchy. The static CPU tree here has continuously runnable leaves and a uniform charge per turn. Multiplying the local rates along a path explains why group weights in the ratio $1:2$ can produce unequal leaf rates after rounding. The [Lean proof](../EEVDF/Pairwise.lean) covers the local estimates, their composition and the concrete group example. The unrestricted tree induction is in the paper.

## Unequal service across Linux runqueues

A migration rule can enforce a constant bound. For a continuously runnable thread with a fixed feasible weight, [Li, Baumberger and Hahn, Distributed Weighted Round-Robin, §6.2, Theorem 1](https://people.cs.pitt.edu/~znati/Courses/WANs/Dir-Rel/scheduling/dwrr.pdf#page=9) bound lag relative to GPS between $-3w_{\max}B$ and $2w_{\max}B$, where $B$ is the round slice unit. Part A instead tests the imbalance threshold and queue choices used in the specified Linux domain.

| Work | Finding and connection |
| --- | --- |
| [Meehean, *Towards Transparent CPU Scheduling* (2011), §7.1](https://research.cs.wisc.edu/adsl/Publications/meehean-thesis11.pdf) | The Harmony experiments probe equal-weight loads that do not divide evenly among processors. Repeatedly migrated processes sometimes receive less service. Part A gives a specific periodic mechanism for this behavior. Its 14+12 stationary example also has a feasible even split. |
| [Ok et al., *Lag-based Load Balancing for Linux-based Multiprocessor Systems* (2013)](https://worldcomp-proceedings.com/proc/p2013/FCS3781.pdf) | They measure lag against ideal global CPU time and use it to choose migrations. This directly addresses the failure of per-CPU CFS fairness to imply global fairness. |
| [Lozi et al., *The Linux Scheduler: a Decade of Wasted Cores* (EuroSys 2016)](https://people.ece.ubc.ca/~sasha/papers/eurosys16-final29.pdf) | They identify paths that leave processors idle despite runnable work. The rate discrepancy in the rotation persists with both processors busy. |
| [Kim, Choi and Huh, GVTS (TPDS 2019)](https://jaehyuk-huh.github.io/papers/kim_tc2018_gvts.pdf) | They document share errors with per-CPU virtual time for threads and groups and propose a global clock. Part B separates placement effects from rate errors caused by integer tag advances on a single CPU. |

The [scheduler domain documentation](https://docs.kernel.org/scheduler/sched-domains.html) describes how Linux searches groups for imbalance. The local [EEVDF selection rule](https://docs.kernel.org/scheduler/sched-eevdf.html) ranks eligible tasks on a runqueue. A local choice only determines service relative to that queue's competitors. The [automatic](paper/automatic_eevdf.pdf) and [directed](paper/pairwise_eevdf.pdf) examples therefore have different hypotheses. The latter moves a sole runner back to a busy queue. The ordinary symmetric periodic balancer modeled in Part A cannot do this once the pair has separated.

For placement, [Wangtao's fair placement lag proposal (2025)](https://lkml.iu.edu/hypermail/linux/kernel/2512.2/06503.html) accounts for joins and departures. [Guittot's idle-CPU wakeup proposal (2026)](https://lkml.iu.edu/2612.1/10875.html) proposes resetting lag on enqueue until a fair task has run, so simultaneous wakes do not depend on enqueue order. These are proposals. The replay fixes the actual rules by the [source digests](../linux/replay/sources.sha256) for [Linux stable v6.18.64](https://github.com/gregkh/linux/blob/v6.18.64/kernel/sched/fair.c).

## Raw lag, clamping and response time

[Yang's 2007 discussion](https://lkml.iu.edu/0705.0/1290.html) already uses one heavy task and many light competitors to illustrate lag growth and compare scheduling rules. The [2023 latency-nice discussion](https://lkml.iu.edu/2306.1/00434.html) considers overshoot. [Gao (2024)](https://lkml.iu.edu/2401.1/04470.html) discusses explicit time quanta. The [2025 lag clamping patch](https://lkml.iu.edu/2506.1/09033.html) discusses how a task waiting behind a long slice can lose credit at dequeue. The [2026 origin tracking discussion](https://lkml.iu.edu/2604.0/01107.html) concerns updates to the virtual-time origin.

Part D keeps equal nominal slices and computes the integer mean at the observation. Clipping a value for placement leaves open the size of the raw difference before clipping. The [round theorem](results.md#d-recurring-lag) determines the attainable values at specified round ends. The [archived interval certificate](../linux/measurements/certificate.txt) instead compares changes in recorded service counters. It cannot identify an internal scheduler key.

[Yoon et al. (2025)](https://doi.org/10.1007/s11241-025-09435-x) analyze worst-case response times for CFS using virtual-runtime bounds. A continuously busy worker in Part D has no completion event at which to measure response time. [Kaushik (2026)](https://arxiv.org/abs/2611.19893) studies high-resolution timer re-arming when the same task is selected again. [Bilodeau-Savaria et al. (2026)](https://www.vldb.org/pvldb/vol20/p649-scherzinger.pdf) study scheduling policies for mixed database workloads. The fixed-tick theorem assumes a specified charge at each turn. Neither a timer measurement nor an application latency supplies that hypothesis.

## Announcements, early completion and the historical bound

The [Stoica and Abdel-Wahab technical report, revised January 1996](https://people.eecs.berkeley.edu/~istoica/papers/eevdf-tr-95.pdf) allows a client to finish early. Section 6 uses the client's historical maximum request length in Theorem 1 and gives the individual short-request guarantee in Corollary 2. The [RTSS paper by Stoica et al.](https://doi.org/10.1109/REAL.1996.563725) gives the actual-use update in equation (12). The [author's publications page](https://www.cs.cmu.edu/~istoica/pubs.html) links the proceedings text and the extended account separately.

Let $e$ be the head's eligibility tag, $r$ its announcement, $u$ its actual length and $w$ its weight. The deadline is $e+r/w$ and the next head gets eligibility tag $e+u/w$. A later request can therefore have an earlier deadline. This is the point at which arguments relying on monotone deadlines need another estimate.

| Source statement | Scope of the comparison in Part E |
| --- | --- |
| RTSS §6, Theorem 1 | The completion allowance and the lag bound while overdue both fail on the same strictly selected unit request. |
| RTSS §6, Theorem 2 | The current length need not control inherited lag. The [pair examples](../EEVDF/Pair.lean) distinguish a pending head from an eligible one. |
| RTSS §6, corollary following Theorem 3 | Its premise bounds the requests of the target client. The counterexample satisfies that premise. A bound on every client's announcements gives a different, valid one-quantum estimate. |
| [Goddard and Tang, RTSS Work in Progress (2000), §4](https://www.researchgate.net/publication/228727930_EEVDF_proportional_share_resource_allocation_revisited) | They report a failure of Theorem 1 under membership and weight changes and discuss deadline recomputation. The [forced trace](../EEVDF/Counterexample.lean) holds all weights and the population fixed, so such recomputation has no occasion to run. |

### Where the deadline argument fails

On page 22 of the [extended version of June 22, 1996](https://www.cs.cmu.edu/~istoica/tr.ps.gz), the proof of Theorem 1 partitions active clients by the deadline of their pending request. The set $C(t)$ contains those with deadline later than the target deadline $d$. In Case 1, $t_1$ is the last dispatch through $T$ of a request with deadline later than $d$.

Take $q=1$, $d=24$ and $T=26$ in the [trace for $m=h=6$](../experiments/witness6.csv). The virtual clock reads $t/3$, so the target deadline tag is 8. At time 20, client B wins with tag 14. It finishes early and wins again at times 21 through 26 with tags 2 through 7. Consequently $t_1=20$. The [deadlineCrossing theorem](../EEVDF/Counterexample.lean) certifies the forced states, tags and winners. Applying the report's definitions gives these failures in Case 1.

* **Item 2.** B receives six units over $[20,26)$, exceeding the single quantum allowed in the argument. Successive requests account for the extra service.
* **Item 4.** B stays active but belongs to $C(20)$ and does not belong to $C(26)$ because its pending deadline has fallen below the cutoff.

At $T$ the target's lag is $26/3-7=5/3$. It starts at time 27 and completes at 28. No tie, weight change or departure is needed.

### Related service models

[Jeffay and Goddard (EMSOFT 2001)](https://www.cs.unc.edu/~jeffay/papers/EMSOFT-01.pdf) discuss resource allocation and real-time service models. The eligibility predicate matters when using a lag bound from another formulation. In Part E, a request keeps the tags assigned at issue until it completes, even across several quanta.

[Mace et al., 2DFQ (SIGCOMM 2016)](https://cs.brown.edu/people/jcmace/papers/mace162dfq.pdf) explicitly charge or refund the difference between predicted and measured cost in concurrent service. Part E asks how far another client can fall behind on a single server while such a correction takes effect. The [cutoff potential](../EEVDF/Bound.lean) bounds the effect of unused work and the [fixed-weight argument](paper/eevdf_ams.pdf) isolates the coefficient of a single large error. Linux slice renewal and the separate overlong-turn calculation use different transitions.

## Formal precedents and search limits

[Prosa](https://prosa.mpi-sws.org/) develops machine-checked scheduling theory, including [earliest-deadline-first scheduling](https://prosa.mpi-sws.org/releases/v0.5/spec/with-proofs/prosa.model.schedule.edf.html). EDF orders ready jobs by deadline. EEVDF additionally filters by virtual eligibility and evolves the tags with service. [Fatima, Minhas and Rashid (2026)](https://arxiv.org/abs/2611.37651) formalize general-purpose policies in Rocq, including Stride and CFS, with a shared minimum-key argument and a tree-based CFS model. The [Lean library](../EEVDF.lean) studies service over prefixes and intervals of explicit transition systems. It imports Lean's standard library and uses no external scheduler formalization.

The search on December 21, 2026 covered the original report, proceedings version and citation trail, indexed publications, arXiv full text, Linux documentation and mailing-list archives, GitHub, and indexed Lean community and Palomar pages. Queries combined the algorithm's name and acronym with *actual use*, *refund*, *unused service*, *counterexample*, *lag*, *clamping*, *fair placement*, *hierarchical scheduling*, *intrinsic imbalance*, *GPS*, *Lean*, *Rocq*, *Coq* and *Isabelle*.

The search found earlier objections to the individual guarantees and earlier observations of unequal service on multiple CPUs. It did not locate an independent mechanization of these EEVDF statements, a matching fixed-membership single-refund trace, or the same integer round-end range. The technical memorandum *Practical solutions for proportional share resource allocation problems* (UNL-CSE-2000-514) was identifiable through Goddard and Tang's bibliography. Its full text could not be checked. Unindexed work and different terminology limit the search. These findings do not establish priority.
