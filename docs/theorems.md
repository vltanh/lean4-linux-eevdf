# Lean theorem index

[Result map](results.md) · [Models](../EEVDF/Defs.lean) · [Library](../EEVDF.lean) · [Challenge](../Palomar/Challenge.lean) · [Axiom dependencies](audit.txt)

The links point to declarations. Expand a module to read the statements in its source notation. The [verification guide](verification.md) describes the checks.

| Module | Subject |
| --- | --- |
| [Summary](#summary) | Common ratio criterion, exact ratios, lag spectrum, reference schedules and early completion |
| [Automatic](#automatic) | Load tracking, fork decisions, stationary queues, timing, retries and periodic counts |
| [Migration](#migration) | Directed moves, sparse growth, aligned visits and capacity limits |
| [Pairwise](#pairwise) | Fixed increments, hierarchy, propagation and sharp two-tick cap |
| [Dynamic](#dynamic) | Wake placement, observable deficit and interval inequalities |
| [Fluid](#fluid) | Weighted GPS and weighted mean inequalities |
| [Linux](#linux) | Fixed-tick rounds, exact spectrum, variable turns and measurement arithmetic |
| [Counterexample](#counterexample) | Strict choices, single refund, short-client lag and lateness |
| [Bound](#bound) | Virtual deadline cutoff potential and service inequalities |
| [Pair](#pair) | Inherited lag on a new request |
| [Envelope](#envelope) | Historical maximum and current-request estimates |
| [Population](#population) | Two- and three-client upper estimates |
| [Vector](#vector) | Fixed shares, cutoff accounting and one distinguished error |
| [Turns](#turns) | First-round lag under overlong turns |
| [Solution](#solution) | Palomar comparison statements |

## Summary

[`Summary.threshold`](../EEVDF/Summary.lean#L27) · [`Summary.flat`](../EEVDF/Summary.lean#L53) · [`Summary.tree`](../EEVDF/Summary.lean#L71) · [`Summary.treeAllowance`](../EEVDF/Summary.lean#L89) · [`Summary.forcedMoves`](../EEVDF/Summary.lean#L102) · [`Summary.mobile`](../EEVDF/Summary.lean#L116) · [`Summary.queueSplit`](../EEVDF/Summary.lean#L131) · [`Summary.fixedQueues`](../EEVDF/Summary.lean#L144) · [`Summary.equalShareFails`](../EEVDF/Summary.lean#L165) · [`Summary.tick180`](../EEVDF/Summary.lean#L173) · [`Summary.roundRange`](../EEVDF/Summary.lean#L185) · [`Summary.twoReferences`](../EEVDF/Summary.lean#L200) · [`Summary.refund`](../EEVDF/Summary.lean#L208)

<details><summary>Statements in EEVDF/Summary.lean</summary>

```lean
theorem EEVDF.Summary.threshold {F : Family} {a d : Nat} (hd : 0 < d)
    (upper : Admits F a d) (blocks : ∀ n, F (d * n) (a * n)) (p q : Nat) :
    Admits F p q ↔ q * a ≤ p * d

theorem EEVDF.Summary.flat {a d : Nat} (ha : 0 < a) (hd : 0 < d) (p q : Nat) :
    Admits (intervals (Pairwise.Turns a d)) p q ↔ q * a ≤ p * d

theorem EEVDF.Summary.tree (firstChild : Bool) (p q : Nat) :
    Admits (intervals (child firstChild)) p q ↔ q * 42105 ≤ p * 42104

theorem EEVDF.Summary.treeAllowance (side : Bool) :
    (∀ k b, intervals (child side) k b → 42104 * b ≤ 42105 * k + 84208) ∧
    intervals (child side) 0 2

theorem EEVDF.Summary.forcedMoves (p q : Nat) :
    Admits directed p q ↔ q * 9200000 ≤ p * 8000000

theorem EEVDF.Summary.mobile (firstResident : Bool) (p q : Nat) :
    Admits (intervals (rotation firstResident)) p q ↔ q * 33 ≤ p * 22

theorem EEVDF.Summary.queueSplit {n : Nat} (hn : n = 11 ∨ n = 24) :
    let split := if n = 11 then (7, 6) else (14, 12)
    Automatic.Burst n split ∧
    ∀ s m u, Automatic.Burst n s → Automatic.Checks s m u → s = split ∧ u = split

theorem EEVDF.Summary.fixedQueues {n : Nat} (hn : n = 11 ∨ n = 24) (D p q : Nat) :
    Admits (stationary n D) p q ↔ q * 7 ≤ p * 6

theorem EEVDF.Summary.equalShareFails (D : Nat) (side : Bool) :
    ¬ Admits (intervals (rotation side)) 1 1 ∧
    ¬ Admits (stationary 11 D) 1 1 ∧ ¬ Admits (stationary 24 D) 1 1 ∧
    ¬ Admits directed 1 1 ∧ ¬ Admits (intervals (child side)) 1 1

theorem EEVDF.Summary.tick180 (half : Bool) :
    Linux.Prefix half 116 1 32 ∧
    ∀ h, Linux.Prefix half h 1 32 → h + 64 = 180 ∧
      Linux.zeroAt h 1 - h * Linux.Q = 26212765

theorem EEVDF.Summary.roundRange (half : Bool) (start L : Nat) (h : 1 ≤ start) :
    (∃ p k, start ≤ p ∧ p < start + 2000000 ∧ Linux.Prefix half k p 32 ∧
      Linux.zeroAt k p - k * Linux.Q = L) ↔ 25761702 ≤ L ∧ L ≤ 27038297

theorem EEVDF.Summary.twoReferences (Q n : Nat) :
    ∃ k b v j, Dynamic.Pair Q k b v j ∧ k + b = 2 * n * Q ∧
      b - j = n * Q ∧ 2 * k = k + b

theorem EEVDF.Summary.refund (c d : Nat) :
    ∃ p h s, 4 ≤ h ∧ d * (2 * h + 1) < 2 * (p + h) + 2 ∧
      Three.Forced p h s ∧ Three.wins p h s .K ∧
      Three.clock s = 3 * s.k + h ∧
      Three.clock (Three.serve s .K) + 2 = 3 * Three.due p h s .K + h ∧
      3 * c < h ∧ c + 2 < h
```

</details>

## Automatic

[`Automatic.peltStep`](../EEVDF/Automatic.lean#L16) · [`Automatic.rawBand`](../EEVDF/Automatic.lean#L20) · [`Automatic.quotientBand`](../EEVDF/Automatic.lean#L24) · [`Automatic.forkTable`](../EEVDF/Automatic.lean#L52) · [`Automatic.forced`](../EEVDF/Automatic.lean#L54) · [`Automatic.allForks`](../EEVDF/Automatic.lean#L62) · [`Automatic.reachable`](../EEVDF/Automatic.lean#L71) · [`Automatic.splits`](../EEVDF/Automatic.lean#L80) · [`Automatic.stable`](../EEVDF/Automatic.lean#L85) · [`Automatic.fixed`](../EEVDF/Automatic.lean#L98) · [`Automatic.separated`](../EEVDF/Automatic.lean#L110) · [`Automatic.fromSpread`](../EEVDF/Automatic.lean#L115) · [`Automatic.rate`](../EEVDF/Automatic.lean#L126) · [`Automatic.beatsCap`](../EEVDF/Automatic.lean#L141) · [`Automatic.pairStep`](../EEVDF/Automatic.lean#L152) · [`Automatic.retry`](../EEVDF/Automatic.lean#L159) · [`Automatic.warmClocks`](../EEVDF/Automatic.lean#L166) · [`Automatic.clocks`](../EEVDF/Automatic.lean#L183) · [`Automatic.turns`](../EEVDF/Automatic.lean#L186) · [`Automatic.certificatePeriod`](../EEVDF/Automatic.lean#L193) · [`Automatic.rotationNoCap`](../EEVDF/Automatic.lean#L200) · [`Automatic.stationary`](../EEVDF/Automatic.lean#L209)

<details><summary>Statements in EEVDF/Automatic.lean</summary>

```lean
theorem EEVDF.Automatic.peltStep {w e f : Nat} (hw : 1024 ≤ w) (h : e ≤ 48 * w)
    (step : 1000 * f ≤ 979 * e + 1000 * (w + 1) ∨ 2 * f ≤ e + 4 * (w + 1)) :
    f ≤ 48 * w

theorem EEVDF.Automatic.rawBand {n : Nat} (hn : 1 ≤ n ∧ n ≤ 14) :
    48 * (1024 * n) < 46718 * (n + 1)

theorem EEVDF.Automatic.quotientBand {n d value : Nat} (hn : 1 ≤ n ∧ n ≤ 14)
    (hd : 46718 ≤ d) (hlo : 1024 * n * d ≤ value + 48 * (1024 * n))
    (hhi : value ≤ 1024 * n * d + 48 * (1024 * n)) : band n (value / d)

theorem EEVDF.Automatic.forkTable : ∀ n : Fin 24, robust (ideal n.val) = true

theorem EEVDF.Automatic.forced {s : State} {x y : Nat} (h : robust s = true)
    (a : band s.1 x) (b : band s.2 y) :
    next s x y = next s s.1 s.2

theorem EEVDF.Automatic.allForks {n : Nat} {s : State} (h : Burst n s) (hn : n ≤ 24) :
    s = ideal n

theorem EEVDF.Automatic.reachable (n : Nat) (hn : n ≤ 24) : Burst n (ideal n)

theorem EEVDF.Automatic.splits : ideal 11 = (7, 6) ∧ ideal 24 = (14, 12)

theorem EEVDF.Automatic.stable {n : Nat} {s : State} (h : Burst n s) (hn : n = 11 ∨ n = 24) :
    still s

theorem EEVDF.Automatic.fixed {s u : State} {n m : Nat} (b : Burst n s) (hn : n = 11 ∨ n = 24)
    (c : Checks s m u) : u = s

theorem EEVDF.Automatic.separated (src dst : Nat) (h : src = 1) :
    ¬ (1 < src) ∧ ¬ (1 < src - dst) ∧ src = 1

theorem EEVDF.Automatic.fromSpread (xs : List Nat) (a d : Nat)
    (h : ∀ v ∈ xs, v ≤ a + d ∧ a ≤ v + d) : localShare xs.length xs.sum a d

theorem EEVDF.Automatic.rate {s : State} {n H B K D : Nat} (b : Burst n s)
    (hn : n = 11 ∨ n = 24) (light : localShare s.2 H B D)
    (heavy : localShare s.1 H K D) :
    let p := if n = 11 then 42 else 84
    H + p * K ≤ p * B + 2 * p * D ∧ p * B ≤ H + p * K + 2 * p * D

theorem EEVDF.Automatic.beatsCap {s : State} {n H B K D C : Nat} (b : Burst n s)
    (hn : n = 11 ∨ n = 24) (light : localShare s.2 H B D)
    (heavy : localShare s.1 H K D) (long : 84 * (C + 2 * D) < H) :
    K + C < B

theorem EEVDF.Automatic.pairStep {e v z : Nat} (h : 0 < e ∧ e < 4000000) (p : e % 2 = 0)
    (hz : e ≤ z) :
    v < v + e ∧ v + e < v + 4000000 ∧
    v + 4000000 < v + e + 4000000 ∧
    (v + 4000000 + (v + e + 4000000)) / 2 - (v + 4000000) = e / 2 ∧
    z - 2 * (e / 2) + e = z ∧ z - 2 * (e / 2) < z

theorem EEVDF.Automatic.retry {cost budget : Nat} (c : 1022 ≤ cost ∧ cost ≤ 1023)
    (b : 511 ≤ budget ∧ budget ≤ 512) :
    budget < cost ∧ cost / 2 ≤ budget

theorem EEVDF.Automatic.warmClocks (r : Nat) (h : 8 ≤ r ∧ r ≤ 20 ∧ r % 2 = 0) :
    let start := 1305 - r
    let a := 15 - start % 15
    let b := 15 - (start - 263) % 15
    0 < start % 15 ∧ 0 < (start - 263) % 15 ∧
    (a = r ∨ a + 15 = r) ∧ b + 7 = r

theorem EEVDF.Automatic.clocks :
    7 + 15 = 22 ∧ 15 + 7 = 22 ∧ nextDue (7, 15) = (7, 15)

theorem EEVDF.Automatic.turns (n : Nat) : counts n = (22 * n, 33 * n, 33 * n)

theorem EEVDF.Automatic.certificatePeriod :
    49450 - 4394 = 45056 ∧ 45056 = 2048 * 22 ∧
    counts 1024 = (22528, 33792, 33792) ∧
    (45056 * 4000000) % 1048576 = 0

theorem EEVDF.Automatic.rotationNoCap (C : Nat) :
    ∃ n x a b, counts n = (x, a, b) ∧ x + C < a ∧ x + C < b ∧
      4 * (a - x) = 44 * n ∧ 4 * (b - x) = 44 * n

theorem EEVDF.Automatic.stationary {a d x y : Nat}
    (lo : 1022 * (a + d) ≤ x) (hi : y ≤ 1026 * a) (noPull : 100 * x ≤ 117 * y) :
    1000 * d ≤ 175 * a ∧ (1 ≤ d → 6 ≤ a) ∧ (2 ≤ d → 12 ≤ a) ∧
    (4 ≤ d → 23 ≤ a)
```

</details>

## Migration

[`Migration.phase`](../EEVDF/Migration.lean#L19) · [`Migration.negativeAtExit`](../EEVDF/Migration.lean#L44) · [`Migration.extraPair`](../EEVDF/Migration.lean#L52) · [`Migration.growth`](../EEVDF/Migration.lean#L58) · [`Migration.realize`](../EEVDF/Migration.lean#L68) · [`Migration.noCap`](../EEVDF/Migration.lean#L82) · [`Migration.visit`](../EEVDF/Migration.lean#L94) · [`Migration.cap`](../EEVDF/Migration.lean#L111) · [`Migration.attainable`](../EEVDF/Migration.lean#L120) · [`Migration.placement`](../EEVDF/Migration.lean#L135) · [`Migration.sparse`](../EEVDF/Migration.lean#L143) · [`Migration.roundEligibility`](../EEVDF/Migration.lean#L159) · [`Migration.noUniformSlope`](../EEVDF/Migration.lean#L163)

<details><summary>Statements in EEVDF/Migration.lean</summary>

```lean
theorem EEVDF.Migration.phase {e p : Nat} (k d : Nat) (he : early e) (hp : late p) :
    let kt := k + T
    let bt := d + (T - e)
    let joinK := kt + p
    let joinB := bt + p
    let kd := renew kt (k + R)
    let bd := renew joinB (renew bt (d + R))
    let placed := joinK
    let placedDeadline := placed + (bd - joinB)
    renew (k + e) (k + R) = k + R ∧
    renew bt (d + R) = d + R ∧
    bd = joinB + R ∧ kd = kt + R ∧
    saved joinB joinB = 0 ∧ joinK < kd ∧ kd < placedDeadline ∧
    renew (kt + T) kd = kt + T + R ∧
    placed < kt + T ∧
    renew (placed + T) placedDeadline = placed + T + R ∧
    kt + T < placed + T ∧ placed + T = kt + T + p ∧
    400000 ≤ (T - e + p + T) - 2 * T

theorem EEVDF.Migration.negativeAtExit {e p : Nat} (k : Nat) (he : early e) (hp : late p) :
    -600000 ≤ saved (k + e) (k + p) ∧ saved (k + e) (k + p) ≤ -200000

theorem EEVDF.Migration.extraPair {p : Nat} (k : Nat) (hp : late p) :
    k < k + p ∧ k + p < k + T ∧ k + T < k + p + T ∧ (k + p + T) - (k + T) = p

theorem EEVDF.Migration.growth {n h k b : Nat} (r : Periods n h k b) :
    k + 400000 * n ≤ b ∧ b ≤ k + 1200000 * n ∧ h + T * n = 2 * k

theorem EEVDF.Migration.realize (n : Nat) :
    Periods n (12000000 * n) (8000000 * n) (9200000 * n)

theorem EEVDF.Migration.noCap (C : Nat) :
    ∃ n h k b, Periods n h k b ∧ k + C < b

theorem EEVDF.Migration.visit {i j : Nat} {next : Bool} (w : Alt i j next) :
    (next = true → j ≤ i ∧ i ≤ j + 1) ∧
    (next = false → i ≤ j ∧ j ≤ i + 1)

theorem EEVDF.Migration.cap {n k b : Nat} (r : Visits n k b) :
    b ≤ k + n * T ∧ k ≤ b + n * T

theorem EEVDF.Migration.attainable (n : Nat) : Visits n (n * T) (2 * n * T)

theorem EEVDF.Migration.placement {k d e p : Nat} (he : e % 2 = 0) (hp : p % 2 = 0) :
    place true (k + e) (saved (k + e) (k + p)) = (↑(k + p) : Int) ∧
    place false d (saved (k + e) (k + p)) = (d : Int) ∧
    place true (k + T + p) (saved (d + (T - e) + p) (d + (T - e) + p)) = (↑(k + T + p) : Int)

theorem EEVDF.Migration.sparse (n : Nat) :
    ∃ h k b, Periods n h k b ∧ h = 4000000 * (n * n + 2 * n) ∧ b = k + 1200000 * n

theorem EEVDF.Migration.roundEligibility {m j : Nat} (h : j < m + 1) (w : Nat) (hw : 0 < w) :
    j * w < (m + 1) * w

theorem EEVDF.Migration.noUniformSlope (r C : Nat) :
    ∃ m k b : Nat, b = (m + 1) * k ∧ r * k + C < b
```

</details>

## Pairwise

[`Pairwise.progress`](../EEVDF/Pairwise.lean#L12) · [`Pairwise.tagBound`](../EEVDF/Pairwise.lean#L21) · [`Pairwise.exactCounts`](../EEVDF/Pairwise.lean#L30) · [`Pairwise.noCap`](../EEVDF/Pairwise.lean#L45) · [`Pairwise.intervalBound`](../EEVDF/Pairwise.lean#L59) · [`Pairwise.flatExample`](../EEVDF/Pairwise.lean#L73) · [`Pairwise.splitExample`](../EEVDF/Pairwise.lean#L77) · [`Pairwise.conversions`](../EEVDF/Pairwise.lean#L84) · [`Pairwise.hierarchy`](../EEVDF/Pairwise.lean#L90) · [`Pairwise.hierarchicalNoCap`](../EEVDF/Pairwise.lean#L100) · [`Pairwise.spread`](../EEVDF/Pairwise.lean#L111) · [`Pairwise.compose`](../EEVDF/Pairwise.lean#L117) · [`Pairwise.rootProgress`](../EEVDF/Pairwise.lean#L127) · [`Pairwise.rootRange`](../EEVDF/Pairwise.lean#L136) · [`Pairwise.correctedCap`](../EEVDF/Pairwise.lean#L140) · [`Pairwise.correctedSharp`](../EEVDF/Pairwise.lean#L150)

<details><summary>Statements in EEVDF/Pairwise.lean</summary>

```lean
theorem EEVDF.Pairwise.progress (a b n : Nat) : ∃ i j, Turns a b i j ∧ i + j = n

theorem EEVDF.Pairwise.tagBound {i j a b : Nat} (h : Turns a b i j) :
    i * a ≤ j * b + a ∧ j * b ≤ i * a + b

theorem EEVDF.Pairwise.exactCounts {i j m n a b : Nat} (ha : 0 < a) (hb : 0 < b)
    (p : Turns a b i j) (len : i + j = m + n) (equal : m * a = n * b) :
    i = m ∧ j = n

theorem EEVDF.Pairwise.noCap {a b x y : Nat} (ha : 0 < a) (hb : 0 < b) (bias : b * y < a * x)
    (C : Nat) : ∃ i j, Turns a b i j ∧ i * y + C < j * x

theorem EEVDF.Pairwise.intervalBound {a b x y i j u v : Nat}
    (p : Turns a b i j) (q : Turns a b (i + u) (j + v))
    (bias : a * x ≤ b * y) :
    v * x * b ≤ u * y * b + (a + b) * x

theorem EEVDF.Pairwise.flatExample (C : Nat) :
    ∃ i j, Turns 4000000 4995121 i j ∧ i * 820 + C < j * 1024

theorem EEVDF.Pairwise.splitExample (C : Nat) :
    ∃ i j, Turns 4995121 4995120 i j ∧ i + C < j

theorem EEVDF.Pairwise.conversions :
    4750 * 1024 / 100 = 48640 ∧ 9500 * 1024 / 100 = 97280 ∧
    groupCharge 48640 = 84210 ∧ groupCharge 97280 = 42104 ∧
    4000000 * 5237765 / 4194304 = 4995121 ∧ 2 * (2000000 * 5237765 / 4194304) = 4995120

theorem EEVDF.Pairwise.hierarchy {i j u v n : Nat}
    (top : Turns 84210 42104 i j) (localPair : Turns 4000000 4000000 u v)
    (account : u + v = j) (len : i + j = 126314 * n) :
    i = 42104 * n ∧ u = 42105 * n ∧ v = 42105 * n ∧ u = i + n

theorem EEVDF.Pairwise.hierarchicalNoCap (C : Nat) :
    ∃ i j u v, Turns 84210 42104 i j ∧ Turns 4000000 4000000 u v ∧
      u + v = j ∧ i + C < u

theorem EEVDF.Pairwise.spread {v d low s o next : Int}
    (win : d ≤ low + s) (endGrant : next ≤ d + o) (mono : v ≤ next) :
    v ≤ low + s + o ∧ next ≤ low + s + o

theorem EEVDF.Pairwise.compose {n x y a b p q e f : Nat}
    (localBound : q * y ≤ p * x + f) (up : b * x ≤ a * n + e) :
    b * q * y ≤ p * a * n + p * e + b * f

theorem EEVDF.Pairwise.rootProgress (n : Nat) : ∃ i j, Root i j ∧ i + j = n

theorem EEVDF.Pairwise.rootRange {i j : Nat} (t : Root i j) :
    i * 84210 < j * 42104 + 84210 ∧ j * 42104 ≤ i * 84210 + 42104

theorem EEVDF.Pairwise.correctedCap {i j u v : Nat} (s : Root i j) (t : Root u v) :
    first v * 42104 + i * 42105 ≤ first j * 42104 + u * 42105 + 84208 ∧
    second v * 42104 + i * 42105 ≤ second j * 42104 + u * 42105 + 84208

theorem EEVDF.Pairwise.correctedSharp :
    (∃ i j, Root i j ∧ Root i (j + 3) ∧ first (j + 3) = first j + 2) ∧
    (∃ i j, Root i j ∧ Root i (j + 3) ∧ second (j + 3) = second j + 2)
```

</details>

## Dynamic

[`Dynamic.restore`](../EEVDF/Dynamic.lean#L15) · [`Dynamic.delayed`](../EEVDF/Dynamic.lean#L20) · [`Dynamic.invariant`](../EEVDF/Dynamic.lean#L22) · [`Dynamic.quarter`](../EEVDF/Dynamic.lean#L27) · [`Dynamic.cycles`](../EEVDF/Dynamic.lean#L35) · [`Dynamic.sharp`](../EEVDF/Dynamic.lean#L43) · [`Dynamic.unbounded`](../EEVDF/Dynamic.lean#L48) · [`Dynamic.strictCycles`](../EEVDF/Dynamic.lean#L59) · [`Dynamic.priceSum`](../EEVDF/Dynamic.lean#L89) · [`Dynamic.roster`](../EEVDF/Dynamic.lean#L102) · [`Dynamic.lastGrant`](../EEVDF/Dynamic.lean#L114) · [`Dynamic.serviceCap`](../EEVDF/Dynamic.lean#L120) · [`Dynamic.interval`](../EEVDF/Dynamic.lean#L137) · [`Dynamic.pairGPS`](../EEVDF/Dynamic.lean#L141) · [`Dynamic.rectangle`](../EEVDF/Dynamic.lean#L148)

<details><summary>Statements in EEVDF/Dynamic.lean</summary>

```lean
theorem EEVDF.Dynamic.restore {v k g k' : Nat} (old : v ≤ k) (saved : g ≤ (k + v) / 2 - v)
    (later : k ≤ k') : v ≤ k' - 2 * g ∧ k' - 2 * g ≤ k'

theorem EEVDF.Dynamic.delayed {v k : Nat} (clear : v < (k + v) / 2) : v ≤ k

theorem EEVDF.Dynamic.invariant {Q k b v j : Nat} (p : Pair Q k b v j) :
    b ≤ v ∧ v ≤ k + Q ∧ j ≤ k

theorem EEVDF.Dynamic.quarter {Q k b v j : Nat} (p : Pair Q k b v j) :
    2 * ((b : Int) - j) ≤ (k : Int) + b + Q - 2 * j ∧
    2 * ((b : Int) - j) ≤ (k : Int) + b + Q

theorem EEVDF.Dynamic.cycles (Q n : Nat) :
    Pair Q (n * Q) (n * Q) (n * Q) 0

theorem EEVDF.Dynamic.sharp (Q n : Nat) :
    Pair Q (n * Q) (n * Q + Q) (n * Q + Q) 0 ∧
    2 * (n * Q + Q) = n * Q + (n * Q + Q) + Q

theorem EEVDF.Dynamic.unbounded (Q M : Nat) (positive : 0 < Q) :
    ∃ k b v j, Pair Q k b v j ∧ 2 * M + j < b

theorem EEVDF.Dynamic.strictCycles (n : Nat) :
    Pair 4000000 (n * 8500000) (n * 3500000) (n * 8500000) (n * 2000000) ∧
    n * 3500000 - n * 2000000 = n * 1500000

theorem EEVDF.Dynamic.priceSum (xs : List Entry) (L K : Int)
    (ok : ∀ i ∈ xs, 0 ≤ i.x ∧ i.f ≤ L + i.p ∧ i.p * i.x ≤ i.a * K + i.u) :
    total (fun i => i.f * i.x) xs ≤
      L * total Entry.x xs + total Entry.a xs * K + total Entry.u xs

theorem EEVDF.Dynamic.roster (xs : List Entry) (L K D : Int)
    (ok : ∀ i ∈ xs, 0 ≤ i.x ∧ i.f ≤ L + i.p ∧ i.p * i.x ≤ i.a * K + i.u)
    (share : D ≤ total (fun i => i.f * i.x) xs)
    (budget : total Entry.a xs ≤ L) (nonneg : 0 ≤ K) :
    D ≤ L * (K + total Entry.x xs) + total Entry.u xs

theorem EEVDF.Dynamic.lastGrant {v k V d r q o w : Int}
    (eligible : v ≤ V) (win : k ≤ V → d ≤ k + r)
    (span : w ≤ v + q) (over : w ≤ d + o) :
    w ≤ k + max q (r + o)

theorem EEVDF.Dynamic.serviceCap {x V K c J E : Int}
    (account : x ≤ V + J + E) (last : V ≤ K + c) : x ≤ K + c + J + E

theorem EEVDF.Dynamic.interval {qK qB x y h : Int} (hb : 0 ≤ qB) (g : Gap qK qB x y h) :
    -qK ≤ x ∧ -qK ≤ y ∧ y ≤ qB ∧ h ≤ y - x ∧ h ≤ qK + qB

theorem EEVDF.Dynamic.pairGPS {qK qB x y h D : Int} (hb : 0 ≤ qB)
    (g : Gap qK qB x y h) (busy : 2 * D ≤ h) : 2 * D ≤ qK + qB

theorem EEVDF.Dynamic.rectangle {p b : Int} (p1 : 1600000 ≤ p) (p2 : p ≤ 2600000)
    (b1 : 3300000 ≤ b) (b2 : b ≤ 3900000) :
    4000000 - p < b ∧ 8000000 - p < 2 * b ∧ p + 2 * b < 12000000 ∧
    900000 ≤ b - (4000000 - p) ∧ b - (4000000 - p) ≤ 2500000
```

</details>

## Fluid

[`Fluid.crossing`](../EEVDF/Fluid.lean#L31) · [`Fluid.one`](../EEVDF/Fluid.lean#L38) · [`Fluid.collect`](../EEVDF/Fluid.lean#L59) · [`Fluid.fluidBound`](../EEVDF/Fluid.lean#L70) · [`Fluid.meanSum`](../EEVDF/Fluid.lean#L97) · [`Fluid.meanBound`](../EEVDF/Fluid.lean#L112)

<details><summary>Statements in EEVDF/Fluid.lean</summary>

```lean
theorem EEVDF.Fluid.crossing {a w x y g h c d d' z : Int}
    (localCap : a * x ≤ w * y + a * c) (gps : w * h ≤ a * g)
    (balance : d' = d + h - y)
    (peak : z = a * (x - g) + w * d') : z ≤ a * c + w * d

theorem EEVDF.Fluid.one {a W Z : Int} {i : Peer} (pos : 0 < a) (p : Peak a W Z i) :
    W * i.z ≤ a * cost W i + i.w * Z

theorem EEVDF.Fluid.collect (a W Z : Int) (rows : List Peer) (pos : 0 < a)
    (cert : ∀ i ∈ rows, Peak a W Z i) :
    W * sum Peer.z rows ≤ a * sum (cost W) rows + sum Peer.w rows * Z

theorem EEVDF.Fluid.fluidBound (a W D : Int) (rows : List Peer) (pos : 0 < a)
    (weights : W = a + sum Peer.w rows)
    (recorded : W * D ≤ sum Peer.z rows)
    (cert : ∀ i ∈ rows, Peak a W (sum Peer.z rows) i) :
    W * D ≤ sum (cost W) rows

theorem EEVDF.Fluid.meanSum (M : Int) (xs : List Lead)
    (ok : ∀ i ∈ xs, 0 ≤ i.w ∧ i.x ≤ max M i.cap) :
    accum (fun i => i.w * i.x) xs ≤ accum Lead.w xs * M + accum (excess M) xs

theorem EEVDF.Fluid.meanBound (a M : Int) (xs : List Lead)
    (ok : ∀ i ∈ xs, 0 ≤ i.w ∧ i.x ≤ max M i.cap)
    (budget : accum (excess M) xs ≤ a * M) :
    accum (fun i => i.w * i.x) xs ≤ (a + accum Lead.w xs) * M
```

</details>

## Linux

[`Linux.reciprocal`](../EEVDF/Linux.lean#L17) · [`Linux.noSkip`](../EEVDF/Linux.lean#L20) · [`Linux.choice`](../EEVDF/Linux.lean#L27) · [`Linux.cap`](../EEVDF/Linux.lean#L32) · [`Linux.extendAux`](../EEVDF/Linux.lean#L45) · [`Linux.complete`](../EEVDF/Linux.lean#L65) · [`Linux.reachable`](../EEVDF/Linux.lean#L72) · [`Linux.lastPeer`](../EEVDF/Linux.lean#L82) · [`Linux.everyRound`](../EEVDF/Linux.lean#L88) · [`Linux.afterStartup`](../EEVDF/Linux.lean#L95) · [`Linux.secondRound`](../EEVDF/Linux.lean#L102) · [`Linux.beforeLast`](../EEVDF/Linux.lean#L113) · [`Linux.phaseLag`](../EEVDF/Linux.lean#L123) · [`Linux.phaseBlock`](../EEVDF/Linux.lean#L140) · [`Linux.spectrum`](../EEVDF/Linux.lean#L159) · [`Linux.interval`](../EEVDF/Linux.lean#L175) · [`Linux.Variable.oneTurn`](../EEVDF/Linux.lean#L184) · [`Linux.Variable.twoTicks`](../EEVDF/Linux.lean#L189) · [`Linux.Variable.heavyBound`](../EEVDF/Linux.lean#L196) · [`Linux.Variable.cannotRepeat`](../EEVDF/Linux.lean#L203) · [`Linux.Variable.lagFloor`](../EEVDF/Linux.lean#L208)

<details><summary>Statements in EEVDF/Linux.lean</summary>

```lean
theorem EEVDF.Linux.reciprocal : charge Q = D ∧ charge R = S ∧ 15 * D ≤ 1024 * Q

theorem EEVDF.Linux.noSkip (b : Bool) (h p a : Nat)
    (hready : 1504 * ((p + 1) * D) ≤ total h p a) :
    pReady h p a ∧ peerTag b p < peerTag b (p + 1)

theorem EEVDF.Linux.choice (b : Bool) (h p a : Nat) : winK b h p a ∨ winP b h p a

theorem EEVDF.Linux.cap {b : Bool} {h p a : Nat} (run : Prefix b h p a) :
    h * Q + R ≤ p * D + S + Q ∧ a ≤ 32

theorem EEVDF.Linux.extendAux {b : Bool} {p : Nat} (fuel : Nat) :
    ∀ h a, Prefix b h p a → h + a + fuel = p * D + S + Q + 32 →
      ∃ k, h ≤ k ∧ Prefix b k p 32

theorem EEVDF.Linux.complete {b : Bool} {h p a : Nat} (run : Prefix b h p a) :
    ∃ k, h ≤ k ∧ Prefix b k p 32

theorem EEVDF.Linux.reachable (b : Bool) (p : Nat) : ∃ h, Prefix b h p 32

theorem EEVDF.Linux.lastPeer {b : Bool} {h p : Nat} (run : Prefix b h p 32) :
    winP b h p 31

theorem EEVDF.Linux.everyRound {b : Bool} {h p : Nat} (run : Prefix b h p 32) :
    h * Q + 25761702 ≤ zeroAt h p ∧
    1504 * (h * Q + 25761702) ≤ 1024 * ((h + 32 * (p + 1)) * Q)

theorem EEVDF.Linux.afterStartup {b : Bool} {h p : Nat} (run : Prefix b h p 32) (pos : 1 ≤ p) :
    zeroAt h p ≤ h * Q + 27038297

theorem EEVDF.Linux.secondRound {b : Bool} {h : Nat} (run : Prefix b h 1 32) :
    h = 116 ∧ h + 64 = 180 ∧ zeroAt h 1 = 490212765 ∧
    zeroAt h 1 - h * Q = 26212765 ∧ 2 * (R + Q) < zeroAt h 1 - h * Q

theorem EEVDF.Linux.beforeLast {b : Bool} {h p : Nat} (run : Prefix b h p 32) (pos : 1 ≤ p) :
    p * D + S ≤ h * Q + R ∧ h * Q + R ≤ p * D + S + Q

theorem EEVDF.Linux.phaseLag {b : Bool} {h p j : Nat} (run : Prefix b h p 32)
    (pos : 1 ≤ p) (small : 1 ≤ j) (large : j < 2000000)
    (phase : (p * D + S - R) % Q = 2 * j) :
    zeroAt h p - h * Q = (480 * (80720000 + 2 * j)) / 1504

theorem EEVDF.Linux.phaseBlock (start j : Nat) (small : j < 2000000) :
    ∃ p, start ≤ p ∧ p < start + 2000000 ∧ (p * D + S - R) % Q = 2 * j

theorem EEVDF.Linux.spectrum (b : Bool) (start L : Nat) (pos : 1 ≤ start)
    (lo : 25761702 ≤ L) (hi : L ≤ 27038297) :
    ∃ p, start ≤ p ∧ p < start + 2000000 ∧
      (∃ h, Prefix b h p 32) ∧
      ∀ h, Prefix b h p 32 → zeroAt h p - h * Q = L

theorem EEVDF.Linux.interval (l₀ l₁ : Int) (eq : l₁ - l₀ ≥ 1024 * 67998707) :
    l₁ - l₀ > 1744 * 39925846 ∧ (l₀ < -(1744 * 13600000) ∨ 1744 * 13600000 < l₁)

theorem EEVDF.Linux.Variable.oneTurn {x y start : Nat} (hi : x + y ≤ 4100000) (phase : start ≤ 1000000) :
    start + charge x + charge y ≤ 280893333

theorem EEVDF.Linux.Variable.twoTicks {x y z : Nat} (lo : 3800000 ≤ x + y) (next : 3770000 ≤ z) :
    516778664 ≤ charge x + charge y + charge z

theorem EEVDF.Linux.Variable.heavyBound {v tag peer chargeK : Nat} (limit : peer ≤ 280893333)
    (selected : v ≤ peer ∨ tag ≤ peer + S)
    (ordinary : v ≤ 1000000 ∨ v + R ≤ tag + 30000)
    (cap : chargeK ≤ 4100000) : v + chargeK ≤ 473369999

theorem EEVDF.Linux.Variable.cannotRepeat {v peer : Nat} (small : peer ≤ 280893333)
    (done : 516778664 ≤ v) (picked : v ≤ peer ∨ v ≤ peer + S) : False

theorem EEVDF.Linux.Variable.lagFloor {v : Nat} (xs : List Nat)
    (k : v ≤ 473369999) (many : xs.length = 32)
    (peers : ∀ x ∈ xs, 516778664 ≤ x) :
    v + 13853829 ≤ (1024 * v + 15 * xs.sum) / 1504
```

</details>

## Counterexample

[`Three.wellFormed`](../EEVDF/Counterexample.lean#L15) · [`Three.recurrence`](../EEVDF/Counterexample.lean#L21) · [`Three.untouched`](../EEVDF/Counterexample.lean#L28) · [`Three.first`](../EEVDF/Counterexample.lean#L40) · [`Three.middle`](../EEVDF/Counterexample.lean#L49) · [`Three.burst`](../EEVDF/Counterexample.lean#L63) · [`Three.deadlineCrossing`](../EEVDF/Counterexample.lean#L74) · [`Three.violation`](../EEVDF/Counterexample.lean#L91) · [`Three.arbitrarilyBad`](../EEVDF/Counterexample.lean#L102) · [`Three.smallRelative`](../EEVDF/Counterexample.lean#L111)

<details><summary>Statements in EEVDF/Counterexample.lean</summary>

```lean
theorem EEVDF.Three.wellFormed (p h : Nat) (s : State) (i : Client) :
    let g := head p h s i
    g.v ≤ service s i ∧ service s i < g.v + g.u ∧ g.u ≤ g.r ∧
    (g.r ≠ g.u → i = B ∧ g.v = 0 ∧ g.r = g.u + 2 * h + 1)

theorem EEVDF.Three.recurrence (p h : Nat) (s : State) (i : Client) :
    let g := head p h s i
    let g' := head p h (serve s i) i
    (service s i + 1 < g.v + g.u → g'.v = g.v ∧ g'.r = g.r ∧ g'.u = g.u) ∧
    (service s i + 1 = g.v + g.u → g'.v = g.v + g.u)

theorem EEVDF.Three.untouched (p h : Nat) (s : State) (i j : Client) (ne : i ≠ j) :
    head p h (serve s i) j = head p h s j

theorem EEVDF.Three.first (p h n : Nat) (hn : n ≤ p + h) :
    Forced p h ⟨n, 2 * n, 0⟩

theorem EEVDF.Three.middle (p h n : Nat) (hn : n ≤ p) (hh : 4 ≤ h) :
    Forced p h ⟨p + h + 1 + n, 2 * (p + h) + 1, 1 + 2 * n⟩

theorem EEVDF.Three.burst (p h n : Nat) (hn : n ≤ h) (hh : 4 ≤ h) :
    Forced p h (atRun p h n)

theorem EEVDF.Three.deadlineCrossing (n : Nat) (hn : n ≤ 6) :
    let s : State := ⟨7, 13, n⟩
    Forced 0 6 s ∧ wins 0 6 s B ∧ clock s = 20 + n ∧
    due 0 6 s K = 8 ∧ due 0 6 s B = (if n = 0 then 14 else n + 1)

theorem EEVDF.Three.violation (p h : Nat) (hh : 4 ≤ h) :
    let s := atRun p h h
    Forced p h s ∧ wins p h s K ∧ Forced p h (serve s K) ∧
    clock s = 3 * s.k + h ∧ clock (serve s K) + 2 = 3 * due p h s K + h ∧
    clock s > 3 * s.k + 3 ∧ clock (serve s K) > 3 * due p h s K + 1

theorem EEVDF.Three.arbitrarilyBad (c p : Nat) :
    ∃ h s, Forced p h s ∧ wins p h s K ∧
      clock s > 3 * s.k + 3 * c ∧ clock (serve s K) > 3 * due p h s K + c

theorem EEVDF.Three.smallRelative (c d : Nat) :
    ∃ p h s, 4 ≤ h ∧ d * (2 * h + 1) < 2 * (p + h) + 2 ∧
      Forced p h s ∧ wins p h s K ∧ clock s > 3 * s.k + 3 * c ∧
      clock (serve s K) > 3 * due p h s K + c
```

</details>

## Bound

[`Bound.rearrange`](../EEVDF/Bound.lean#L44) · [`Bound.shift`](../EEVDF/Bound.lean#L52) · [`Bound.othersNonpos`](../EEVDF/Bound.lean#L66) · [`Bound.guardOfPending`](../EEVDF/Bound.lean#L85) · [`Bound.residual`](../EEVDF/Bound.lean#L110) · [`Bound.step`](../EEVDF/Bound.lean#L116) · [`Bound.leave`](../EEVDF/Bound.lean#L153) · [`Bound.invariant`](../EEVDF/Bound.lean#L181) · [`Bound.lower`](../EEVDF/Bound.lean#L194) · [`Bound.budget`](../EEVDF/Bound.lean#L215) · [`Bound.poolNonneg`](../EEVDF/Bound.lean#L226) · [`Bound.weighted`](../EEVDF/Bound.lean#L236) · [`Bound.short`](../EEVDF/Bound.lean#L253)

<details><summary>Statements in EEVDF/Bound.lean</summary>

```lean
theorem EEVDF.Bound.rearrange (f : Row → Int) {xs ys : List Row} (h : xs.Perm ys) :
    total f xs = total f ys

theorem EEVDF.Bound.shift (xs : List Row) (D V U : Int) :
    phi D U xs = phi D V xs + weight xs * (U - V)

theorem EEVDF.Bound.othersNonpos {r : Row} {xs : List Row} {D V : Int}
    (late : D < r.d) (h : beats V r xs) (lo : V < D) : phi D V xs ≤ 0

theorem EEVDF.Bound.guardOfPending {V D : Int} {r : Row} {xs : List Row}
    (best : beats V r xs) (pend : ∃ x ∈ r :: xs, x.d ≤ D) :
    r.d ≤ D ∨ V < D

theorem EEVDF.Bound.residual {x y : Row} {q E : Int}
    (cap : x.w * (y.v - x.v) ≤ q) (unused : x.w * (x.d - y.v) ≤ E) :
    x.w * (x.d - x.v) ≤ q + E

theorem EEVDF.Bound.step {D q E V U : Int} {x y : Row} {xs : List Row}
    (h : Move D q E V U x y xs) (ep : 0 ≤ E)
    (prior : phi D V (x :: xs) < q + E) : phi D U (y :: xs) < q + E

theorem EEVDF.Bound.leave {D q E V U : Int} {x : Row} {xs : List Row}
    (best : beats V x xs) (guard : x.d ≤ D ∨ V < D)
    (finalCap : x.w * (x.d - x.v) ≤ q + E)
    (jump : weight xs * (U - V) = lag V x)
    (prior : phi D V (x :: xs) < q + E) : phi D U xs < q + E

theorem EEVDF.Bound.invariant {D q E V : Int} {xs : List Row} (qp : 0 < q) (ep : 0 ≤ E)
    (h : History D q E V xs) : phi D V xs < q + E

theorem EEVDF.Bound.lower {D V : Int} (xs : List Row)
    (active : ∀ r ∈ xs, r.a ≤ V) : pool D xs * (V - D) ≤ phi D V xs

theorem EEVDF.Bound.budget {D q E V : Int} {x : Row} {xs : List Row}
    (qp : 0 < q) (ep : 0 ≤ E) (h : History D q E V (x :: xs))
    (active : ∀ r ∈ xs, r.a ≤ V) (due : x.d ≤ D) :
    x.w * (D - x.v) + (x.w + pool D xs) * (V - D) < q + E

theorem EEVDF.Bound.poolNonneg (D : Int) (xs : List Row) : 0 ≤ pool D xs

theorem EEVDF.Bound.weighted {D q E V U : Int} {x : Row} {xs : List Row}
    (qp : 0 < q) (ep : 0 ≤ E) (h : History D q E V (x :: xs))
    (active : ∀ r ∈ xs, r.a ≤ V) (due : x.d ≤ D) (small : x.w * (D - x.v) ≤ U) :
    (x.w + pool D xs) * lag V x < pool D xs * U + x.w * (q + E)

theorem EEVDF.Bound.short {D q E V : Int} {x : Row} {xs : List Row}
    (qp : 0 < q) (ep : 0 ≤ E) (h : History D q E V (x :: xs))
    (active : ∀ r ∈ xs, r.a ≤ V) (due : x.d ≤ D) (small : x.w * (D - x.v) ≤ q) :
    (x.w + pool D xs) * lag V x < (x.w + pool D xs) * q + x.w * E
```

</details>

## Pair

[`Pair.initialRun`](../EEVDF/Pair.lean#L26) · [`Pair.ahead`](../EEVDF/Pair.lean#L34) · [`Pair.behind`](../EEVDF/Pair.lean#L40)

<details><summary>Statements in EEVDF/Pair.lean</summary>

```lean
theorem EEVDF.Pair.initialRun (n u i : Nat) (pos : 0 < u) (le : i ≤ n) : Run n u i 0

theorem EEVDF.Pair.ahead (n : Nat) (hn : 3 ≤ n) :
    Run n (n + 1) n 0 ∧ tags n n n = (n, n + 1) ∧
    2 * (tags n n n).1 > n ∧ n + 2 < 2 * n

theorem EEVDF.Pair.behind (n : Nat) (hn : 4 ≤ n) :
    Run n 1 n 1 ∧ tags (n + 1) 1 1 = (1, 2) ∧ 2 * 2 < n + 1 ∧ 2 * 1 + 2 < n + 1
```

</details>

## Envelope

[`Bound.tagRange`](../EEVDF/Envelope.lean#L26) · [`Bound.current`](../EEVDF/Envelope.lean#L44) · [`Bound.lateness`](../EEVDF/Envelope.lean#L61)

<details><summary>Statements in EEVDF/Envelope.lean</summary>

```lean
theorem EEVDF.Bound.tagRange {x : Row} {B : Int} {ds : List Past}
    (valid : compatible x B ds) :
    x.d ≤ pastMax ds x.d ∧ x.w * (pastMax ds x.d - x.e) ≤ max (announced x) B

theorem EEVDF.Bound.current {D H V B : Int} {x : Row} {xs : List Row} {ds : List Past}
    (hp : 0 < H) (hist : History D H 0 V (x :: xs))
    (active : ∀ r ∈ xs, r.a ≤ V) (valid : compatible x B ds)
    (cut : D = pastMax ds x.d) :
    (x.w + pool D xs) * lag V x <
      pool D xs * (max (announced x) B - used x) + x.w * H

theorem EEVDF.Bound.lateness {D H V B : Int} {x : Row} {xs : List Row} {ds : List Past}
    (hp : 0 < H) (hist : History D H 0 V (x :: xs))
    (active : ∀ r ∈ xs, r.a ≤ V) (valid : compatible x B ds)
    (cut : D = pastMax ds x.d) :
    x.w * ((x.w + pool D xs) * (V - x.d)) <
      x.w * (H - (announced x - used x)) + pool D xs * max 0 (B - announced x)
```

</details>

## Population

[`Population.below`](../EEVDF/Population.lean#L21) · [`Population.safeCost`](../EEVDF/Population.lean#L48) · [`Population.one`](../EEVDF/Population.lean#L58) · [`Population.symmetry`](../EEVDF/Population.lean#L119) · [`Population.bound`](../EEVDF/Population.lean#L124) · [`Population.service`](../EEVDF/Population.lean#L142) · [`Population.two`](../EEVDF/Population.lean#L151) · [`Population.three`](../EEVDF/Population.lean#L160)

<details><summary>Statements in EEVDF/Population.lean</summary>

```lean
theorem EEVDF.Population.below {w D : Int} (y : Peer w D) : y.s ≤ cover y

theorem EEVDF.Population.safeCost {f g h D q c : Int} {y : Peer g D} {z : Peer h D}
    (fp : 0 ≤ f) (gp : 0 ≤ g) (hp : 0 ≤ h) (rem : f * D ≤ c + q)
    (a : cover y ≤ g * D) (b : cover z ≤ h * D) : cost f c y z ≤ (g + h) * q

theorem EEVDF.Population.one {f g h D q H c L : Int} {y u : Peer g D} {z : Peer h D}
    (fp : 0 ≤ f) (gp : 0 ≤ g) (hp : 0 ≤ h) (qp : 0 ≤ q) (rem : f * D ≤ c + q)
    (base : (g + h) * q ≤ L) (solo : f * q + h * q ≤ L)
    (both : 0 < g → 0 < h → f * H ≤ L) (positive : 0 < g)
    (prior : cost f c y z ≤ L) (step : Update f g h D q H c y z u) :
    cost f c u z ≤ L

theorem EEVDF.Population.symmetry {g h D : Int} (f c : Int) (y : Peer g D) (z : Peer h D) :
    cost f c y z = cost f c z y

theorem EEVDF.Population.bound {f g h D q H c L : Int} {y : Peer g D} {z : Peer h D}
    (fp : 0 ≤ f) (gp : 0 < g) (hp : 0 ≤ h) (qp : 0 ≤ q) (rem : f * D ≤ c + q)
    (base : (g + h) * q ≤ L) (left : f * q + h * q ≤ L)
    (right : 0 < h → f * q + g * q ≤ L) (both : 0 < h → f * H ≤ L)
    (path : Path f g h D q H c y z) : cost f c y z ≤ L

theorem EEVDF.Population.service {f g h D V c : Int} {y : Peer g D} {z : Peer h D}
    (fp : 0 ≤ f) (conserve : (f + g + h) * V = c + y.s + z.s) :
    (f + g + h) * (f * V - c) ≤ cost f c y z

theorem EEVDF.Population.two {f g D q H c V : Int} {y : Peer g D} {z : Peer 0 D}
    (fp : 0 < f) (gp : 0 < g) (qp : 0 < q) (rem : f * D ≤ c + q)
    (path : Path f g 0 D q H c y z) (conserve : (f + g) * V = c + y.s + z.s) :
    (f + g) * (f * V - c) ≤ max (g * q) (f * q)

theorem EEVDF.Population.three {f g h D q H c V : Int} {y : Peer g D} {z : Peer h D}
    (fp : 0 < f) (gp : 0 < g) (hp : 0 < h) (qp : 0 < q) (rem : f * D ≤ c + q)
    (path : Path f g h D q H c y z) (conserve : (f + g + h) * V = c + y.s + z.s) :
    (f + g + h) * (f * V - c) ≤ max ((f + g + h) * q) (f * H)
```

</details>

## Vector

[`Bound.spillShift`](../EEVDF/Vector.lean#L14) · [`Bound.compareCutoffs`](../EEVDF/Vector.lean#L25) · [`Bound.accounting`](../EEVDF/Vector.lean#L36) · [`Bound.blend`](../EEVDF/Vector.lean#L53)

<details><summary>Statements in EEVDF/Vector.lean</summary>

```lean
theorem EEVDF.Bound.spillShift {D T : Int} (ord : D ≤ T) (y : Row) :
    spill D y ≤ spill T y + y.w * (T - D)

theorem EEVDF.Bound.compareCutoffs {D T : Int} (ord : D ≤ T) (ys : List Row) :
    total (spill D) ys ≤ total (spill T) ys + weight ys * (T - D)

theorem EEVDF.Bound.accounting {D V : Int} {xs : List Row}
    (nonneg : 0 ≤ D) (arr : ∀ x ∈ xs, x.a = 0) :
    phi D V xs = total (lag V) xs + total (spill D) xs

theorem EEVDF.Bound.blend {g a P q E B x : Int} (gp : 0 < g) (ap : 0 ≤ a)
    (old : P < q + B + a * x) (new : P < q + E - g * x) :
    (a + g) * (P - q) < a * E + g * B
```

</details>

## Turns

[`Turns.alternate`](../EEVDF/Turns.lean#L20) · [`Turns.finish`](../EEVDF/Turns.lean#L26) · [`Turns.linear`](../EEVDF/Turns.lean#L32)

<details><summary>Statements in EEVDF/Turns.lean</summary>

```lean
theorem EEVDF.Turns.alternate (n i : Nat) (le : i ≤ n) : Round (2 * n) i i

theorem EEVDF.Turns.finish (n i : Nat) (le : i ≤ n) : Round (2 * n) n (n + i)

theorem EEVDF.Turns.linear (n : Nat) (pos : 0 < n) :
    0 < 2 * n ∧ Round (2 * n) n (2 * n) ∧ (n + 2 * n) - 2 * n = n
```

</details>

## Solution

[`EEVDFClaim.threshold`](../Palomar/Solution.lean#L13) · [`EEVDFClaim.mobile`](../Palomar/Solution.lean#L18) · [`EEVDFClaim.queueSplit`](../Palomar/Solution.lean#L22) · [`EEVDFClaim.fixedQueues`](../Palomar/Solution.lean#L28) · [`EEVDFClaim.forcedMoves`](../Palomar/Solution.lean#L32) · [`EEVDFClaim.sparse`](../Palomar/Solution.lean#L37) · [`EEVDFClaim.flat`](../Palomar/Solution.lean#L41) · [`EEVDFClaim.tree`](../Palomar/Solution.lean#L45) · [`EEVDFClaim.treeAllowance`](../Palomar/Solution.lean#L49) · [`EEVDFClaim.equalShareFails`](../Palomar/Solution.lean#L54) · [`EEVDFClaim.quarter`](../Palomar/Solution.lean#L61) · [`EEVDFClaim.sharp`](../Palomar/Solution.lean#L67) · [`EEVDFClaim.twoReferences`](../Palomar/Solution.lean#L72) · [`EEVDFClaim.tick180`](../Palomar/Solution.lean#L77) · [`EEVDFClaim.roundRange`](../Palomar/Solution.lean#L83) · [`EEVDFClaim.spectrum`](../Palomar/Solution.lean#L89) · [`EEVDFClaim.wellFormed`](../Palomar/Solution.lean#L97) · [`EEVDFClaim.recurrence`](../Palomar/Solution.lean#L104) · [`EEVDFClaim.deadlineCrossing`](../Palomar/Solution.lean#L112) · [`EEVDFClaim.refund`](../Palomar/Solution.lean#L118)

<details><summary>Statements in Palomar/Solution.lean</summary>

```lean
theorem EEVDFClaim.threshold {F : Family} {a d : Nat} (hd : 0 < d)
    (upper : Admits F a d) (blocks : ∀ n, F (d * n) (a * n)) (p q : Nat) :
    Admits F p q ↔ q * a ≤ p * d

theorem EEVDFClaim.mobile (firstResident : Bool) (p q : Nat) :
    Admits (intervals (rotation firstResident)) p q ↔ q * 33 ≤ p * 22

theorem EEVDFClaim.queueSplit {n : Nat} (hn : n = 11 ∨ n = 24) :
    let split := if n = 11 then (7, 6) else (14, 12)
    Automatic.Burst n split ∧
    ∀ s m u, Automatic.Burst n s → Automatic.Checks s m u → s = split ∧ u = split

theorem EEVDFClaim.fixedQueues {n : Nat} (hn : n = 11 ∨ n = 24) (D p q : Nat) :
    Admits (stationary n D) p q ↔ q * 7 ≤ p * 6

theorem EEVDFClaim.forcedMoves (p q : Nat) :
    Admits directed p q ↔ q * 9200000 ≤ p * 8000000

theorem EEVDFClaim.sparse (n : Nat) :
    ∃ h k b, Periods n h k b ∧ h = 4000000 * (n * n + 2 * n) ∧ b = k + 1200000 * n

theorem EEVDFClaim.flat {a d : Nat} (ha : 0 < a) (hd : 0 < d) (p q : Nat) :
    Admits (intervals (Pairwise.Turns a d)) p q ↔ q * a ≤ p * d

theorem EEVDFClaim.tree (firstChild : Bool) (p q : Nat) :
    Admits (intervals (child firstChild)) p q ↔ q * 42105 ≤ p * 42104

theorem EEVDFClaim.treeAllowance (side : Bool) :
    (∀ k b, intervals (child side) k b → 42104 * b ≤ 42105 * k + 84208) ∧
    intervals (child side) 0 2

theorem EEVDFClaim.equalShareFails (D : Nat) (side : Bool) :
    ¬ Admits (intervals (rotation side)) 1 1 ∧
    ¬ Admits (stationary 11 D) 1 1 ∧ ¬ Admits (stationary 24 D) 1 1 ∧
    ¬ Admits directed 1 1 ∧ ¬ Admits (intervals (child side)) 1 1

theorem EEVDFClaim.quarter {Q k b v j : Nat} (p : Pair Q k b v j) :
    2 * ((b : Int) - j) ≤ (k : Int) + b + Q - 2 * j ∧
    2 * ((b : Int) - j) ≤ (k : Int) + b + Q

theorem EEVDFClaim.sharp (Q n : Nat) :
    Pair Q (n * Q) (n * Q + Q) (n * Q + Q) 0 ∧
    2 * (n * Q + Q) = n * Q + (n * Q + Q) + Q

theorem EEVDFClaim.twoReferences (Q n : Nat) :
    ∃ k b v j, Dynamic.Pair Q k b v j ∧ k + b = 2 * n * Q ∧
      b - j = n * Q ∧ 2 * k = k + b

theorem EEVDFClaim.tick180 (half : Bool) :
    Linux.Prefix half 116 1 32 ∧
    ∀ h, Linux.Prefix half h 1 32 → h + 64 = 180 ∧
      Linux.zeroAt h 1 - h * Linux.Q = 26212765

theorem EEVDFClaim.roundRange (half : Bool) (start L : Nat) (h : 1 ≤ start) :
    (∃ p k, start ≤ p ∧ p < start + 2000000 ∧ Linux.Prefix half k p 32 ∧
      Linux.zeroAt k p - k * Linux.Q = L) ↔ 25761702 ≤ L ∧ L ≤ 27038297

theorem EEVDFClaim.spectrum (b : Bool) (start L : Nat) (pos : 1 ≤ start)
    (lo : 25761702 ≤ L) (hi : L ≤ 27038297) :
    ∃ p, start ≤ p ∧ p < start + 2000000 ∧
      (∃ h, Prefix b h p 32) ∧
      ∀ h, Prefix b h p 32 → zeroAt h p - h * Q = L

theorem EEVDFClaim.wellFormed (p h : Nat) (s : State) (i : Client) :
    let g := head p h s i
    g.v ≤ service s i ∧ service s i < g.v + g.u ∧ g.u ≤ g.r ∧
    (g.r ≠ g.u → i = B ∧ g.v = 0 ∧ g.r = g.u + 2 * h + 1)

theorem EEVDFClaim.recurrence (p h : Nat) (s : State) (i : Client) :
    let g := head p h s i
    let g' := head p h (serve s i) i
    (service s i + 1 < g.v + g.u → g'.v = g.v ∧ g'.r = g.r ∧ g'.u = g.u) ∧
    (service s i + 1 = g.v + g.u → g'.v = g.v + g.u)

theorem EEVDFClaim.deadlineCrossing (n : Nat) (hn : n ≤ 6) :
    let s : State := ⟨7, 13, n⟩
    Forced 0 6 s ∧ wins 0 6 s B ∧ clock s = 20 + n ∧
    due 0 6 s K = 8 ∧ due 0 6 s B = (if n = 0 then 14 else n + 1)

theorem EEVDFClaim.refund (c d : Nat) :
    ∃ p h s, 4 ≤ h ∧ d * (2 * h + 1) < 2 * (p + h) + 2 ∧
      Three.Forced p h s ∧ Three.wins p h s .K ∧
      Three.clock s = 3 * s.k + h ∧
      Three.clock (Three.serve s .K) + 2 = 3 * Three.due p h s .K + h ∧
      3 * c < h ∧ c + 2 < h
```

</details>
