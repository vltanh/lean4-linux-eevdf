module

public import EEVDF

/-! Proofs of the service comparisons, lag bounds and forced request trace. -/

public section

open EEVDF EEVDF.Summary

namespace EEVDFClaim

theorem threshold {F : Family} {a d : Nat} (hd : 0 < d)
    (upper : Admits F a d) (blocks : ∀ n, F (d * n) (a * n)) (p q : Nat) :
    Admits F p q ↔ q * a ≤ p * d :=
  Summary.threshold hd upper blocks p q

theorem mobile (firstResident : Bool) (p q : Nat) :
    Admits (intervals (rotation firstResident)) p q ↔ q * 33 ≤ p * 22 :=
  Summary.mobile firstResident p q

theorem queueSplit {n : Nat} (hn : n = 11 ∨ n = 24) :
    let split := if n = 11 then (7, 6) else (14, 12)
    Automatic.Burst n split ∧
    ∀ s m u, Automatic.Burst n s → Automatic.Checks s m u → s = split ∧ u = split :=
  Summary.queueSplit hn

theorem fixedQueues {n : Nat} (hn : n = 11 ∨ n = 24) (D p q : Nat) :
    Admits (stationary n D) p q ↔ q * 7 ≤ p * 6 :=
  Summary.fixedQueues hn D p q

theorem forcedMoves (p q : Nat) :
    Admits directed p q ↔ q * 9200000 ≤ p * 8000000 :=
  Summary.forcedMoves p q

open EEVDF.Migration in
theorem sparse (n : Nat) :
    ∃ h k b, Periods n h k b ∧ h = 4000000 * (n * n + 2 * n) ∧ b = k + 1200000 * n :=
  Migration.sparse n

theorem flat {a d : Nat} (ha : 0 < a) (hd : 0 < d) (p q : Nat) :
    Admits (intervals (Pairwise.Turns a d)) p q ↔ q * a ≤ p * d :=
  Summary.flat ha hd p q

theorem tree (firstChild : Bool) (p q : Nat) :
    Admits (intervals (child firstChild)) p q ↔ q * 42105 ≤ p * 42104 :=
  Summary.tree firstChild p q

theorem treeAllowance (side : Bool) :
    (∀ k b, intervals (child side) k b → 42104 * b ≤ 42105 * k + 84208) ∧
    intervals (child side) 0 2 :=
  Summary.treeAllowance side

theorem equalShareFails (D : Nat) (side : Bool) :
    ¬ Admits (intervals (rotation side)) 1 1 ∧
    ¬ Admits (stationary 11 D) 1 1 ∧ ¬ Admits (stationary 24 D) 1 1 ∧
    ¬ Admits directed 1 1 ∧ ¬ Admits (intervals (child side)) 1 1 :=
  Summary.equalShareFails D side

open EEVDF.Dynamic in
theorem quarter {Q k b v j : Nat} (p : Pair Q k b v j) :
    2 * ((b : Int) - j) ≤ (k : Int) + b + Q - 2 * j ∧
    2 * ((b : Int) - j) ≤ (k : Int) + b + Q :=
  Dynamic.quarter p

open EEVDF.Dynamic in
theorem sharp (Q n : Nat) :
    Pair Q (n * Q) (n * Q + Q) (n * Q + Q) 0 ∧
    2 * (n * Q + Q) = n * Q + (n * Q + Q) + Q :=
  Dynamic.sharp Q n

theorem twoReferences (Q n : Nat) :
    ∃ k b v j, Dynamic.Pair Q k b v j ∧ k + b = 2 * n * Q ∧
      b - j = n * Q ∧ 2 * k = k + b :=
  Summary.twoReferences Q n

theorem tick180 (half : Bool) :
    Linux.Prefix half 116 1 32 ∧
    ∀ h, Linux.Prefix half h 1 32 → h + 64 = 180 ∧
      Linux.zeroAt h 1 - h * Linux.Q = 26212765 :=
  Summary.tick180 half

theorem roundRange (half : Bool) (start L : Nat) (h : 1 ≤ start) :
    (∃ p k, start ≤ p ∧ p < start + 2000000 ∧ Linux.Prefix half k p 32 ∧
      Linux.zeroAt k p - k * Linux.Q = L) ↔ 25761702 ≤ L ∧ L ≤ 27038297 :=
  Summary.roundRange half start L h

open EEVDF.Linux in
theorem spectrum (b : Bool) (start L : Nat) (pos : 1 ≤ start)
    (lo : 25761702 ≤ L) (hi : L ≤ 27038297) :
    ∃ p, start ≤ p ∧ p < start + 2000000 ∧
      (∃ h, Prefix b h p 32) ∧
      ∀ h, Prefix b h p 32 → zeroAt h p - h * Q = L :=
  Linux.spectrum b start L pos lo hi

open EEVDF.Three EEVDF.Three.Client in
theorem wellFormed (p h : Nat) (s : State) (i : Client) :
    let g := head p h s i
    g.v ≤ service s i ∧ service s i < g.v + g.u ∧ g.u ≤ g.r ∧
    (g.r ≠ g.u → i = B ∧ g.v = 0 ∧ g.r = g.u + 2 * h + 1) :=
  Three.wellFormed p h s i

open EEVDF.Three EEVDF.Three.Client in
theorem recurrence (p h : Nat) (s : State) (i : Client) :
    let g := head p h s i
    let g' := head p h (serve s i) i
    (service s i + 1 < g.v + g.u → g'.v = g.v ∧ g'.r = g.r ∧ g'.u = g.u) ∧
    (service s i + 1 = g.v + g.u → g'.v = g.v + g.u) :=
  Three.recurrence p h s i

open EEVDF.Three EEVDF.Three.Client in
theorem deadlineCrossing (n : Nat) (hn : n ≤ 6) :
    let s : State := ⟨7, 13, n⟩
    Forced 0 6 s ∧ wins 0 6 s B ∧ clock s = 20 + n ∧
    due 0 6 s K = 8 ∧ due 0 6 s B = (if n = 0 then 14 else n + 1) :=
  Three.deadlineCrossing n hn

theorem refund (c d : Nat) :
    ∃ p h s, 4 ≤ h ∧ d * (2 * h + 1) < 2 * (p + h) + 2 ∧
      Three.Forced p h s ∧ Three.wins p h s .K ∧
      Three.clock s = 3 * s.k + h ∧
      Three.clock (Three.serve s .K) + 2 = 3 * Three.due p h s .K + h ∧
      3 * c < h ∧ c + 2 < h :=
  Summary.refund c d

end EEVDFClaim
