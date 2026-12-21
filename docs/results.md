# Service bounds and counterexamples

[Overview](paper/overview.pdf) · [Collected papers](paper/eevdf_fairness.pdf) · [Theorem index](theorems.md) · [Prior work](prior-work.md)

The [Challenge](../Palomar/Challenge.lean) states the results selected for comparison in namespace `EEVDFClaim`. The [Solution](../Palomar/Solution.lean) proves them from the library. The index gives the signatures of the supporting theorems, including those outside the comparison. The tables below use the numbering of each individual paper.

## The common test

Let $k$ be target service and $b$ peer service in the same units. For a family $F$ of observations, $r$ is admissible when some constant $C$ satisfies $b-rk\le C$ throughout $F$. For rational $r=p/q$ with $q>0$, [`Admits`](../EEVDF/Defs.lean) clears denominators and uses $qb\le pk+c$. At $q=0$ the Lean formula is still an integer inequality, with no ratio interpretation.

**Overview, Theorem 1.** If $d>0$, $db-ak$ is bounded above and every $(dn,an)$ occurs, then the admissible ratios are exactly $r\ge a/d$. A smaller ratio gives excess $(a-rd)n$ on the blocks. A larger ratio only subtracts more nonnegative target service. [`threshold`](../EEVDF/Summary.lean) uses exact integer blocks. The paper also gives the argument for uniformly bounded errors in the blocks.

| Comparison | Family and endpoint convention | Threshold or conclusion |
| --- | --- | --- |
| `mobile` | Differences of prefixes of alternating visits, including partial visits at tick boundaries | $3/2$ |
| `fixedQueues` | Any local service estimates with common duration and fixed error allowance after the burst | $7/6$ |
| `forcedMoves` | Complete directed cycles, with optional equal pairs of turns | $23/20$ |
| `flat` | Differences of grant counts from positive fixed advances $a,d$, with either tie winner | $a/d$ |
| `tree`, `treeAllowance` | Either alternating child versus the singleton, with the group winning root ties | $42105/42104$ and a sharp two-tick allowance |
| `equalShareFails` | Rotation, either stationary split, directed cycles and either child | No uniform cap at $r=1$ |

`intervals` takes coordinatewise differences of comparable prefix totals. The endpoints can come from different valid runs. An upper bound on this family covers every interval of a single run. The exact repeated blocks used for necessity start at zero. The lower witnesses for stationary queues belong to the error inequalities, which allow exact local sharing and zero subsequent checks.

## A. Automatic balancing

[Paper](paper/automatic_eevdf.pdf) · [Proofs](theorems.md#automatic) · [Source replay and observations](../linux/automatic/README.md)

Both CPUs have equal capacity, separate cores, a shared cache and singleton groups in a symmetric scheduling domain. Workers have nice value zero, identical masks and one fair group. The comparison threshold is 117. The moving case uses synchronized 4 ms ticks, a 1.4 ms slice and a specified order of charging, balancing and dispatch.

| Paper | Result | Evidence and assumptions |
| --- | --- | --- |
| Theorem 1.1 | Already separated workers stay apart. With a moving worker, rates can be $1/2,3/4,3/4$. Fork bursts can instead yield stationary service gaps with slopes $1/42$ and $1/84$. | `separated` checks the singleton arithmetic. The domain classification and event ordering are in the paper. `mobile` starts from the visit pattern. |
| Lemma 2.1 | The mover runs on odd turns of a shared visit. Transferring it after an even turn before redispatch preserves the relative gap and exchanges the CPU roles. | `pairStep` checks the arithmetic for even initial gaps. The paper derives the eligibility and preemption conditions. |
| §2, balance clock and periodic return | Under the specified ordering, a successful pull occurs every 22 ticks. The reduced load state repeats after 45,056 ticks. | `retry`, `warmClocks` and `clocks` check the timing inequalities. [The load calculation](../linux/automatic/cycle.py) and [C replay](../linux/automatic/replay.txt) check the return. `turns` and `certificatePeriod` give the service counts. |
| Lemma 3.1 | The raw load error stays within $48w$. For $1\le n\le14$, the reported load lies between $1023n-1$ and $1025n+1$. | `peltStep` and `quotientBand` use the decay and rounding inequalities derived from the kernel in the paper. |
| Proposition 3.2 | Starting from $(1,1)$, the bursts of 11 and 24 forks force $(7,6)$ and $(14,12)$. Every allowed later load reading preserves the split. | `queueSplit` proves reachability and invariance using `allForks` and `fixed`. Check times after the burst are arbitrary. |
| §3, optimal slopes | The steepest stationary gap in the stated comparison class is $1/42$, or $1/84$ for even populations. | `fromSpread` and `rate` convert local error to service. `stationary` bounds the occupancy difference. The paper optimizes the slopes and derives local spread. |

## B. Migration and hierarchy

[Paper](paper/pairwise_eevdf.pdf) · [Directed moves](theorems.md#migration) · [Integer accounting](theorems.md#pairwise) · [Replay](../linux/pairwise/README.md)

| Paper | Result | Evidence and assumptions |
| --- | --- | --- |
| Theorem 1.1 and §1 | Directed moves, integer group accounting and unequal nice levels each allow unbounded nominal excess. With arbitrary populations and affinities the sharp uniform envelope over duration $H$ is $H$ for every $r\ge0$. | `noCap` in each model and `hierarchicalNoCap` give growing witnesses. `roundEligibility` and `noUniformSlope` give the arithmetic for the unrestricted example. The paper places the target last behind enough peers to fill $H$. |
| Proposition 2.1 and Corollary 2.2 | With $T=4$ ms, leave at $e\in[1.4,1.8]$ ms and return at $T+p$, $p\in[2.2,2.6]$ ms. The services are $2T$ and $2T+p-e$. A gap of $1.2n$ ms persists at horizon $4(n^2+2n)$ ms. | `phase`, `placement`, `growth`, `realize` and `sparse`. Placement uses even nanoseconds. The cycle inequality allows every integer phase, and the extremal phases are even. The paper takes the frequency limit. |
| Proposition 2.3 | With aligned, alternating shared visits and equal solo service, the absolute gap is at most one tick per visit, sharply. | `visit`, `cap` and `attainable` use whole turns. The paper handles fractional endpoints. |
| Theorem 3.1 | The tag gap stays in $[-a,d]$. With $g=\gcd(a,d)$ and a fixed tie winner the sharp allowance at $a/d$ is $T(a+d-g)/d$. Arbitrary ties admit $T(a+d)/d$. | `tagBound`, `exactCounts`, `intervalBound` and `flat` cover the arbitrary-tie comparison. The fixed-tie staircase below uses the paper's residue argument. |
| §3, variable charges | For independent finite menus of service and advance pairs the ratio is the largest target advance per unit service divided by the smallest peer advance per unit service. | The paper uses extremal grants. [Integer checks](../linux/pairwise/exact.py) test fixed-tie formulas. `flatExample`, `splitExample` and `conversions` exhibit concrete charge effects. |
| Theorem 4.1 | At each node normalize inverse advances to probabilities $p_i$. Multiply along paths to get leaf rates $P_X$. The threshold is $P_B/P_K$. | `spread` and `compose` check the induction steps. The general tree induction is in the paper. |
| Proposition 4.2 | Root weights 4750 and 9500 give advances 84210 and 42104. Every 126314 ticks the singleton gets 42104 and each child gets 42105. With group priority on ties the best allowance is 8 ms. | `hierarchy` gives block totals. `treeAllowance` combines `correctedCap` with reachable intervals giving a child two ticks and the singleton none. |

For fixed ties and $r\ge a/d$ the full staircase is

$$
C(r)=T\max_{u\in\mathbb Z,\ 0\le u<d/g}
\left(\left\lceil\frac{(u+1)a}{d}\right\rceil-ru\right).
$$

For nice 0 against nice $+1$, the nominal comparison at $820/1024$ gains 3.046875 ms per 8,995,121 ticks. Splitting the charge of a nice $+1$ peer into equal halves changes its advance from 4,995,121 to 4,995,120. Even equal nominal weights then permit a tick of drift per 9,990,241 turns.

## C. Changing workloads

[Paper](paper/dynamic_eevdf.pdf) · [Runnable shares](theorems.md#dynamic) · [Fluid estimates](theorems.md#fluid) · [Replay and rational schedules](../linux/dynamic/README.md)

Write $D_R$ for the integral of the target's share among the actually runnable workers minus its service. Write $D_G$ for service in GPS on the same job releases minus actual service. GPS maintains its own unfinished work.

| Paper | Result | Evidence and assumptions |
| --- | --- | --- |
| Theorem 2.1 | For an equal pair, let $j$ be target service while its peer is runnable, $H=k+b$ and $Q_B$ the peer grant cap. Then $D_R=(b-j)/2\le\min(H/2,(H+Q_B-2j)/4)$. | `quarter` proves the second branch and its relaxation at $j=0$. The first branch follows from $b\le H$ and $j\ge0$. `sharp` attains the quarter bound. |
| Proposition 2.2 | With the stored gap rule and an attached lower gap of $-Q_K$, peer excess on each interval is at most $Q_K+Q_B$ and $D_G\le(Q_K+Q_B)/2$. | `interval` and `pairGPS` use the gap conditions. The paper derives the last busy interval in GPS. |
| §3, wake paths | A peer running for 4 ms every 8 ms leaves the target 2 ms further behind the observed reference per period. The GPS deficit at every period end is zero. Strict choices also permit a 0.75 ms runnable deficit in 12 ms. | `twoReferences` proves equal service and the doubled deficit at period ends. `strictCycles` gives the strict counts. The [GPS calculation](../linux/dynamic/gps.py) and paper supply the separate fluid schedule. |
| Theorems 4.1 and 5.1 | The finite-roster bounds below are sharp over schedules satisfying the interval inequalities. | `roster` sums the price inequalities. `fluidBound` uses scaled peak inequalities and conservation. The busy-interval reduction, minimization and matching schedules are in the paper. |
| Corollary 6.1 | The bounds remain sharp over varying weights with fixed lower weight ratios and an intermittent target, using busy time. | The paper derives the inequalities and uses constant-weight examples for sharpness over this enlarged class. |
| Proposition 7.1 and §7 | For attached leads bounded as in the paper, $\sum_i w_i(h_i-M)_+\le w_0M$ on each allowed peer set suffices for mean lead at most $M$. For $m$ equal peers with common $h$ the sharp value is $mh/(m+1)$. | `meanBound` checks the weighted inequality. `lastGrant` and `serviceCap` give sufficient interval estimates from grant, placement, jump and rounding allowances. The paper propagates the invariant across membership changes. |

On **every subinterval** assume $A_i-r_i A_K\le c_i$ with $r_i,c_i>0$. Write $f_i=1/(1+r_i)$, $U=1+\sum_i r_i$, and $x_+=\max(x,0)$. Let $\lambda_*=\sum_i r_i(f_i-\lambda_*)_+$. The runnable maximum at fixed horizon and the GPS supremum over horizons and inputs are

$$
\max D_R(H)=\min_{\lambda\ge\lambda_*}
\left(\lambda H+\sum_i c_i(f_i-\lambda)_+\right),
\qquad
\sup D_G=\sum_i(1-r_i/U)c_i.
$$

A prefix bound alone cannot be substituted for an interval bound. A peer can begin to lead the fluid server well after the initial time.

## D. Recurring lag

[Paper](paper/linux_eevdf.pdf) · [Proofs](theorems.md#linux) · [Trace](../linux/replay/full.csv) · [Independent enumeration](../linux/replay/spectrum.txt)

A nice-0 target shares a queue with 32 nice-$+19$ peers. Each charge is 4 ms and the nominal slice is 2.8 ms. The raw lag is the refreshed integer weighted mean minus the target tag. A round ends when every peer completes another turn. In `Prefix half h p a`, $p$ is the zero-based round index and $a$ counts peers served within that round.

Theorem 3.1 gives a general interval for the nice settings $+10,+15,+19$. For $m\ge2$ peers of weight $w$, set $W=1024+mw$. Let $D,S$ be the peer virtual advances for a tick $T$ and nominal slice $R$. If $(m-1)D\ge m(S-R)$, the raw lag $L$ at each round end after the first satisfies

$$
\left\lfloor\frac{mw(D-S+R-T)}{W}\right\rfloor
\le L\le
\left\lfloor\frac{mw(D-S+R)}{W}\right\rfloor .
$$

The lower bound holds from the first round even without the comparison between $D$ and $S-R$. The paper proves this general result. The formal round model specializes to $m=32$, $w=15$.

| Paper | Result | Evidence and assumptions |
| --- | --- | --- |
| Theorem 3.1 | At the end of the second round, tick 180, the target has 116 turns. Raw lag is 26,212,765 ns. Its proportional shortfall rounded to the nearest ns is 26,212,766 ns. The clamped value is 6,800,000 ns. | `tick180` proves reachability and the raw value under either initial deadline convention and all ties. `everyRound` and `afterStartup` give bounds. The [replay](../linux/README.md) checks the clamp. Other weights are treated in the paper. |
| Theorem 3.2 | In every 2,000,000 consecutive rounds after the first, the exact set of raw lags at round ends is every integer from 25,761,702 through 27,038,297 ns. | `roundRange` proves both inclusions. `spectrum` finds a reachable round for each value where every legal prefix gives that value. Common starting tags are required. |
| Proposition 3.3 | With starting spread $b\le38{,}000{,}000$ ns, raw lag and ideal shortfall at each round end are at least $\lfloor480(80720000-b)/1504\rfloor$ ns. | The paper extends the ordering argument to dispersed starts. |
| Theorem 4.1 | With initial spread at most 1 ms, total charge in $[3.8,4.1]$ ms and tail at most 30 μs, the last peer's second turn occurs by turn 188 and gives at least 13,853,829 ns raw lag at its tick. | `Linux.Variable` verifies arithmetic estimates. The paper derives their hypotheses from the charge model. The post-startup spectrum is specific to fixed charges. |

## E. Early completion

[Paper](paper/eevdf_ams.pdf) · [Forced prefix](theorems.md#counterexample) · [Cutoff](theorems.md#bound) · [Reproduction](../experiments/README.md)

[The proof of Theorem 1 in the extended report](prior-work.md#where-the-deadline-argument-fails) uses a partition by current deadline. `deadlineCrossing` verifies the states in which B passes from deadline tag 14 to tag 2 at renewal and continues winning through time 26, while the target tag stays at 8.

In the original rule a head retains its eligibility and deadline while pending. When it finishes, the next eligibility advances by actual use divided by weight. This can move a deadline backwards. Let $q$ be the quantum, $f$ the target share, $r$ its current announcement, $u$ the amount consumed, $B$ its maximum prior unused amount in this spell and $E$ a per-request peer error cap.

| Paper | Result | Evidence and assumptions |
| --- | --- | --- |
| Theorem 3.1 | With unit turns, equal weights and $m=p+h$, $h\ge4$, the forced word is $(KAA)^m KAB (KBB)^p B^h K$. The final target request has lag $h/3$ at dispatch and finishes $h-2$ late. Only the first B request returns service, a fraction $(2h+1)/(2m+2)$. | `wellFormed` and `recurrence` check requests. `refund` makes both losses exceed any given allowance while the error fraction is below any prescribed positive tolerance. [Example](../experiments/witness6.csv) with $m=h=6$, due at 24 and finished at 28. |
| Proposition 3.2 | A unit successor can inherit $-n/2$ of lag while pending before eligibility, or $(n-1)/2$ when already overdue. | [`Pair.ahead` and `Pair.behind`](theorems.md#pair) give the two-client examples. |
| Theorem 4.1 and Corollary 4.2 | For a deadline cutoff $D$ and residual budget $H$, the cutoff potential stays below $H$. With $b=w_K(D-v_K)$, pool weight $P$ and $g=w_K/P$, lag is below $(1-g)b+gH$. | `Bound.invariant`, `budget`, `weighted` and `short` use scaled histories with explicit dispatch and departure conditions. [`current` and `lateness`](theorems.md#envelope) use compatible earlier requests. The paper derives the execution reduction. A historical actual-size cap $U_K>0$ gives lower bound $-(1-f)U_K$ with fixed shares and strict lower bound $-U_K$ with changing membership. |
| Theorem 5.1 and Corollary 5.2 | For $N\ge4$ the simultaneous suprema are given below. When $r=u=q$ and $B=0$, the lag supremum $q+fE$ persists over finite populations with one long announcement, or with every actual request short. | Scaled upper estimates are in Lean. The limiting request streams and the splitting construction are in the paper. |
| Lemma 6.1 and Theorem 6.2 | With smallest peer shares $g_1,g_2$, lag is at most the maximum of $(1-f)q$, $(1-g_1)q$ and $(1-g_1-g_2)q+fE$, omitting the last term for a sole peer. Optimizing over remaining shares gives the population table below. | [`Population.two` and `Population.three`](theorems.md#population) establish upper bounds on projected histories. The general share argument and matching schedules are in the paper. |
| Theorem 7.1 | For target announcements at most $q$, one exceptional request of a peer of share $g$ with error at most $E$, remaining peer share $a=1-f-g$ and every other peer error at most $E_2\le E$, set $C=(aE+gE_2)/(1-f)$. Lag is below $q+fC$. An exact target finishes less than $q+C$ late. | [Cutoff comparison and elimination](theorems.md#vector) are in Lean. For $a>0$ and $E_2=0$, the paper matches the leading coefficients $fa/(1-f)$ and $a/(1-f)$ as $E/q$ grows. |
| Proposition 8.1 and Theorem 8.2 | The separate overlong-turn model permits charges in $[R,Q]$ with nominal slice $R$. For $m$ peers and minimum share $f_*$ the lag lies between $-(1-f)Q$ and $(1-f_*)R+fm(Q-R)$. | [`Turns.linear`](theorems.md#turns) gives a first-round witness for $R=1,Q=2$. The general bound and exact peak below are paper results. |

### What the error bound controls

In Theorem 4.1, $D$ is the largest target deadline tag in the current spell. The pool contains active clients whose arrival tags do not exceed $D$. Each peer request contributes a residual of at most $\min(r_i,q+r_i-u_i)$, so $H=q+E$ suffices. If the target has received $y$ units on this request, then $r-y\le b\le\max(r,B)-y$. With fixed shares, completion time $F$ and real deadline $d$, Corollary 4.2 gives

$$
\operatorname{lag}_K<(1-f)(\max(r,B)-y)+fH,\qquad
F-d<H+\frac{1-f}{f}(B-r)_+-(r-u).
$$

For a fixed population, nondecreasing peer deadlines allow $H=q$. It suffices that each successor announcement covers the unused part of its predecessor. A cap of $q$ on every announcement gives the one-quantum bound even with changing membership under the paper's entry and departure rules. A cap on actual lengths alone fails. Section 3 splits the long exact request among additional clients so that every actual request uses one unit.

### Sharp bounds

For $N\ge4$ with target history as above, the exact pending-lag and completion-lateness suprema over the remaining shares and streams are

$$
(1-f)\max(r,B)+f(q+E),\qquad
q+E+\frac{1-f}{f}(B-r)_+-(r-u).
$$

With target announcements capped at $q$, the sharp lag suprema are

| Population | Supremum |
| --- | --- |
| $N=2$ | $q\max(f,1-f)$ |
| $N=3$ | $\max(q,f(q+E))$ |
| $N\ge4$ | $q+fE$ |

For the constant-turn peak, take weight $x>1$ against $m$ unit peers and set $\rho=R/Q$. For reduced $x=k/l$ the maximum over tie orders is

$$
\frac Q{x+m}\max\left\{
m\left(x-\frac{\lceil l\rho(x-1)\rceil}{l}\right),
x-\frac{\gcd(k,m)}{l}
\right\}.
$$

If the heavy client wins ties, replace the ceiling by $\lfloor l\rho(x-1)\rfloor+1$. For irrational $x$ the supremum is $Q\max\{m(x-\rho(x-1)),x\}/(x+m)$.

## Archived observations

These finite counter readings cover participating workers on a virtual machine. Host interference, clock sampling and accounting delays limit causal interpretation.

| Archive | Observation |
| --- | --- |
| [A. Unpinned workers](../linux/automatic/summary.txt) | In the minute-long run each singleton led each sharer by more than 26.46 CPU seconds after the timing allowance. Migration counts stayed flat. This workload differs from the modeled rotation. |
| [B. Affinity changes](../linux/pairwise/summary.txt) | The 8 s runs requesting moves every 3 ms had a median gap of 575.5 ms. The short trials motivated that interval. |
| [C. Sleep and wake](../linux/dynamic/stats.txt) | The periodic 8 ms condition had a median counter diagnostic of 17.711 ms. The diagnostic uses sampled task counters and cannot reconstruct the full runnable set. |
| [D. Pinned workers](../linux/measurements/certificate.txt) | A selected flat-target interval with 48 nice-$+19$ peers gives at least 39.925846 ms of worker-relative deficit growth. This is a change over an interval. |
| [E. Pinned companion series](../experiments/measurements.txt) | With 16 nice-$+19$ peers the median sampled peak was 17.734 ms. The sampler observes Linux counters, independently of the request recurrence. |
