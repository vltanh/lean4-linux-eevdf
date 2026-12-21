# Lean theorem index

All 146 named theorems in 14 project modules are imported by [EEVDF.lean](EEVDF.lean) and inspected in [Audit.lean](Audit.lean). Use [the research overview](paper/overview.pdf) for the assumptions and [the full volume](paper/eevdf_fairness.pdf) for the mathematical proofs.

## How to read the proofs

Start with [Summary.lean](EEVDF/Summary.lean). Its service pairs list the target first and the peer second. For a multiplier p/q with q positive, `Admits` means that q times peer service minus p times target service has a finite upper bound. The proof uses integer units local to each model.

| Result | Input to the formal argument | Established separately |
|---|---|---|
| Automatic transfers | Counts per visit and the alternating tick pattern | Kernel reduction, timing and integer load return in C and Python |
| Stationary splits | Load bands, burst and subsequent checks, bounded local service error | Derivation of the error recurrence and the local tag spread in the paper |
| Fixed queue and hierarchy | Integer grants, specified group conversion and tie convention | General tree induction and exact fixed-tie residue argument in the paper |
| Directed moves | Complete cycles with bounded phases | Source paths and transfer order in the C replay |
| Changing workloads | Pair projection, scaled roster and peak inequalities | Busy-interval argument, matching lower schedules and continuous time in the paper |
| Single-queue lag | Equal-start prefixes in the 32-peer recurrence | Source extraction, general weights and timing model |
| Original algorithm | Actual-use request recurrence and scaled cutoff inequalities | General extremal constructions and continuous-time reduction |

The [axiom log](audit.txt) lists each theorem separately. The checker allows only `propext`, `Classical.choice` and `Quot.sound`. It does not verify a compiler, the complete Linux kernel or the statistical representativeness of the experiments.

## Jump to a proof

### [Summary.lean](EEVDF/Summary.lean) (10)

Common ratio criterion, five specializations, lag spectrum, two references and early completion.

[`Summary.threshold`](EEVDF/Summary.lean#L28) · [`Summary.flat`](EEVDF/Summary.lean#L59) · [`Summary.tree`](EEVDF/Summary.lean#L81) · [`Summary.forcedMoves`](EEVDF/Summary.lean#L102) · [`Summary.mobile`](EEVDF/Summary.lean#L125) · [`Summary.fixedQueues`](EEVDF/Summary.lean#L145) · [`Summary.equalShareFails`](EEVDF/Summary.lean#L166) · [`Summary.roundRange`](EEVDF/Summary.lean#L175) · [`Summary.twoReferences`](EEVDF/Summary.lean#L190) · [`Summary.refund`](EEVDF/Summary.lean#L198)

### [Automatic.lean](EEVDF/Automatic.lean) (22)

Load tracking, fork decisions, stationary queues, timing, retries and periodic counts.

[`Automatic.peltStep`](EEVDF/Automatic.lean#L11) · [`Automatic.rawBand`](EEVDF/Automatic.lean#L19) · [`Automatic.quotientBand`](EEVDF/Automatic.lean#L23) · [`Automatic.forkTable`](EEVDF/Automatic.lean#L55) · [`Automatic.forced`](EEVDF/Automatic.lean#L57) · [`Automatic.allForks`](EEVDF/Automatic.lean#L69) · [`Automatic.reachable`](EEVDF/Automatic.lean#L78) · [`Automatic.splits`](EEVDF/Automatic.lean#L87) · [`Automatic.stable`](EEVDF/Automatic.lean#L92) · [`Automatic.fixed`](EEVDF/Automatic.lean#L112) · [`Automatic.separated`](EEVDF/Automatic.lean#L124) · [`Automatic.fromSpread`](EEVDF/Automatic.lean#L133) · [`Automatic.rate`](EEVDF/Automatic.lean#L144) · [`Automatic.beatsCap`](EEVDF/Automatic.lean#L159) · [`Automatic.pairStep`](EEVDF/Automatic.lean#L174) · [`Automatic.retry`](EEVDF/Automatic.lean#L181) · [`Automatic.warmClocks`](EEVDF/Automatic.lean#L188) · [`Automatic.clocks`](EEVDF/Automatic.lean#L205) · [`Automatic.turns`](EEVDF/Automatic.lean#L214) · [`Automatic.certificatePeriod`](EEVDF/Automatic.lean#L221) · [`Automatic.rotationNoCap`](EEVDF/Automatic.lean#L228) · [`Automatic.stationary`](EEVDF/Automatic.lean#L237)

### [Migration.lean](EEVDF/Migration.lean) (13)

Directed moves, sparse growth, aligned visits and capacity limits.

[`Migration.phase`](EEVDF/Migration.lean#L15) · [`Migration.negativeAtExit`](EEVDF/Migration.lean#L43) · [`Migration.extraPair`](EEVDF/Migration.lean#L51) · [`Migration.growth`](EEVDF/Migration.lean#L64) · [`Migration.realize`](EEVDF/Migration.lean#L74) · [`Migration.noCap`](EEVDF/Migration.lean#L86) · [`Migration.visit`](EEVDF/Migration.lean#L98) · [`Migration.cap`](EEVDF/Migration.lean#L115) · [`Migration.attainable`](EEVDF/Migration.lean#L124) · [`Migration.placement`](EEVDF/Migration.lean#L143) · [`Migration.sparse`](EEVDF/Migration.lean#L151) · [`Migration.roundEligibility`](EEVDF/Migration.lean#L167) · [`Migration.noUniformSlope`](EEVDF/Migration.lean#L171)

### [Pairwise.lean](EEVDF/Pairwise.lean) (16)

Fixed increments, hierarchy, propagation and sharp two-tick cap.

[`Pairwise.progress`](EEVDF/Pairwise.lean#L12) · [`Pairwise.tagBound`](EEVDF/Pairwise.lean#L21) · [`Pairwise.exactCounts`](EEVDF/Pairwise.lean#L30) · [`Pairwise.noCap`](EEVDF/Pairwise.lean#L45) · [`Pairwise.intervalBound`](EEVDF/Pairwise.lean#L59) · [`Pairwise.flatExample`](EEVDF/Pairwise.lean#L73) · [`Pairwise.splitExample`](EEVDF/Pairwise.lean#L77) · [`Pairwise.conversions`](EEVDF/Pairwise.lean#L84) · [`Pairwise.hierarchy`](EEVDF/Pairwise.lean#L90) · [`Pairwise.hierarchicalNoCap`](EEVDF/Pairwise.lean#L100) · [`Pairwise.spread`](EEVDF/Pairwise.lean#L111) · [`Pairwise.compose`](EEVDF/Pairwise.lean#L117) · [`Pairwise.rootProgress`](EEVDF/Pairwise.lean#L138) · [`Pairwise.rootRange`](EEVDF/Pairwise.lean#L147) · [`Pairwise.correctedCap`](EEVDF/Pairwise.lean#L154) · [`Pairwise.correctedSharp`](EEVDF/Pairwise.lean#L164)

### [Dynamic.lean](EEVDF/Dynamic.lean) (15)

Wake placement, observable deficit and interval inequalities.

[`Dynamic.restore`](EEVDF/Dynamic.lean#L16) · [`Dynamic.delayed`](EEVDF/Dynamic.lean#L21) · [`Dynamic.invariant`](EEVDF/Dynamic.lean#L23) · [`Dynamic.quarter`](EEVDF/Dynamic.lean#L28) · [`Dynamic.cycles`](EEVDF/Dynamic.lean#L36) · [`Dynamic.sharp`](EEVDF/Dynamic.lean#L44) · [`Dynamic.unbounded`](EEVDF/Dynamic.lean#L49) · [`Dynamic.strictCycles`](EEVDF/Dynamic.lean#L60) · [`Dynamic.priceSum`](EEVDF/Dynamic.lean#L90) · [`Dynamic.roster`](EEVDF/Dynamic.lean#L103) · [`Dynamic.lastGrant`](EEVDF/Dynamic.lean#L115) · [`Dynamic.serviceCap`](EEVDF/Dynamic.lean#L121) · [`Dynamic.interval`](EEVDF/Dynamic.lean#L138) · [`Dynamic.pairGPS`](EEVDF/Dynamic.lean#L142) · [`Dynamic.rectangle`](EEVDF/Dynamic.lean#L149)

### [Fluid.lean](EEVDF/Fluid.lean) (6)

Weighted GPS and weighted mean inequalities.

[`Fluid.crossing`](EEVDF/Fluid.lean#L24) · [`Fluid.one`](EEVDF/Fluid.lean#L31) · [`Fluid.collect`](EEVDF/Fluid.lean#L52) · [`Fluid.fluidBound`](EEVDF/Fluid.lean#L63) · [`Fluid.meanSum`](EEVDF/Fluid.lean#L89) · [`Fluid.meanBound`](EEVDF/Fluid.lean#L104)

### [Linux.lean](EEVDF/Linux.lean) (21)

Fixed-tick rounds, exact spectrum, variable turns and measurement arithmetic.

[`Linux.reciprocal`](EEVDF/Linux.lean#L16) · [`Linux.noSkip`](EEVDF/Linux.lean#L30) · [`Linux.choice`](EEVDF/Linux.lean#L37) · [`Linux.cap`](EEVDF/Linux.lean#L48) · [`Linux.extendAux`](EEVDF/Linux.lean#L61) · [`Linux.complete`](EEVDF/Linux.lean#L81) · [`Linux.reachable`](EEVDF/Linux.lean#L88) · [`Linux.lastPeer`](EEVDF/Linux.lean#L98) · [`Linux.everyRound`](EEVDF/Linux.lean#L108) · [`Linux.afterStartup`](EEVDF/Linux.lean#L115) · [`Linux.secondRound`](EEVDF/Linux.lean#L122) · [`Linux.beforeLast`](EEVDF/Linux.lean#L133) · [`Linux.phaseLag`](EEVDF/Linux.lean#L143) · [`Linux.phaseBlock`](EEVDF/Linux.lean#L160) · [`Linux.spectrum`](EEVDF/Linux.lean#L178) · [`Linux.interval`](EEVDF/Linux.lean#L194) · [`Linux.Variable.oneTurn`](EEVDF/Linux.lean#L202) · [`Linux.Variable.twoTicks`](EEVDF/Linux.lean#L207) · [`Linux.Variable.heavyBound`](EEVDF/Linux.lean#L214) · [`Linux.Variable.cannotRepeat`](EEVDF/Linux.lean#L221) · [`Linux.Variable.lagFloor`](EEVDF/Linux.lean#L226)

### [Counterexample.lean](EEVDF/Counterexample.lean) (9)

Strict choices, single refund, short-client lag and lateness.

[`Three.wellFormed`](EEVDF/Counterexample.lean#L39) · [`Three.recurrence`](EEVDF/Counterexample.lean#L45) · [`Three.untouched`](EEVDF/Counterexample.lean#L52) · [`Three.first`](EEVDF/Counterexample.lean#L76) · [`Three.middle`](EEVDF/Counterexample.lean#L85) · [`Three.burst`](EEVDF/Counterexample.lean#L99) · [`Three.violation`](EEVDF/Counterexample.lean#L110) · [`Three.arbitrarilyBad`](EEVDF/Counterexample.lean#L121) · [`Three.smallRelative`](EEVDF/Counterexample.lean#L130)

### [Bound.lean](EEVDF/Bound.lean) (13)

Virtual deadline cutoff potential and service inequalities.

[`Bound.rearrange`](EEVDF/Bound.lean#L33) · [`Bound.shift`](EEVDF/Bound.lean#L41) · [`Bound.othersNonpos`](EEVDF/Bound.lean#L55) · [`Bound.guardOfPending`](EEVDF/Bound.lean#L74) · [`Bound.residual`](EEVDF/Bound.lean#L99) · [`Bound.step`](EEVDF/Bound.lean#L105) · [`Bound.leave`](EEVDF/Bound.lean#L142) · [`Bound.invariant`](EEVDF/Bound.lean#L170) · [`Bound.lower`](EEVDF/Bound.lean#L183) · [`Bound.budget`](EEVDF/Bound.lean#L204) · [`Bound.poolNonneg`](EEVDF/Bound.lean#L215) · [`Bound.weighted`](EEVDF/Bound.lean#L225) · [`Bound.short`](EEVDF/Bound.lean#L242)

### [Pair.lean](EEVDF/Pair.lean) (3)

Inherited lag on a new request.

[`Pair.initialRun`](EEVDF/Pair.lean#L21) · [`Pair.ahead`](EEVDF/Pair.lean#L29) · [`Pair.behind`](EEVDF/Pair.lean#L35)

### [Envelope.lean](EEVDF/Envelope.lean) (3)

Historical maximum and current-request estimates.

[`Bound.tagRange`](EEVDF/Envelope.lean#L19) · [`Bound.current`](EEVDF/Envelope.lean#L37) · [`Bound.lateness`](EEVDF/Envelope.lean#L54)

### [Population.lean](EEVDF/Population.lean) (8)

Two- and three-client upper estimates.

[`Population.below`](EEVDF/Population.lean#L16) · [`Population.safeCost`](EEVDF/Population.lean#L43) · [`Population.one`](EEVDF/Population.lean#L53) · [`Population.symmetry`](EEVDF/Population.lean#L114) · [`Population.bound`](EEVDF/Population.lean#L119) · [`Population.service`](EEVDF/Population.lean#L137) · [`Population.two`](EEVDF/Population.lean#L146) · [`Population.three`](EEVDF/Population.lean#L155)

### [Vector.lean](EEVDF/Vector.lean) (4)

Fixed shares, cutoff accounting and one distinguished error.

[`Bound.spillShift`](EEVDF/Vector.lean#L8) · [`Bound.compareCutoffs`](EEVDF/Vector.lean#L19) · [`Bound.accounting`](EEVDF/Vector.lean#L30) · [`Bound.blend`](EEVDF/Vector.lean#L47)

### [Turns.lean](EEVDF/Turns.lean) (3)

First-round lag under overlong turns.

[`Turns.alternate`](EEVDF/Turns.lean#L15) · [`Turns.finish`](EEVDF/Turns.lean#L21) · [`Turns.linear`](EEVDF/Turns.lean#L27)

## Reproduction

Run `sh check-all.sh --lean-only` to rebuild and compare the index and axiom log. After an intentional source change run `python3 tools/audit.py --write` and inspect the diff. Use `sh check-all.sh` to include all replays and archived measurements.
