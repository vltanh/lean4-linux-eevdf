module

public import Std

/-! Integer scheduling models and the service comparisons on their prefixes. -/

@[expose] public section

namespace EEVDF.Automatic

-- The balance guard reads loads in this band for a queue of size n.
def low (n : Nat) := 1023 * n - 1
def high (n : Nat) := 1025 * n + 1
def band (n x : Nat) := low n ≤ x ∧ x ≤ high n
abbrev State := Nat × Nat

def next (s : State) (x y : Nat) : State :=
  if 100 * x ≤ 117 * y then (s.1 + 1, s.2) else (s.1, s.2 + 1)

inductive Burst : Nat → State → Prop where
  | warm : Burst 0 (1, 1)
  | fork {n s x y} : Burst n s → band s.1 x → band s.2 y → Burst (n + 1) (next s x y)

inductive Checks : State → Nat → State → Prop where
  | start (s) : Checks s 0 s
  | pass {s t u n x y} : Checks s n t → band t.1 x → band t.2 y →
      (100 * x ≤ 117 * y → 100 * y ≤ 117 * x → u = t) → Checks s (n + 1) u

def localShare (q H A D : Nat) := q * A ≤ H + q * D ∧ H ≤ q * A + q * D

-- Each block contains a visit to each resident.
def counts : Nat → Nat × Nat × Nat
  | 0 => (0, 0, 0)
  | n + 1 => let (x, a, b) := counts n; (x + 22, a + 33, b + 33)

end EEVDF.Automatic

namespace EEVDF.Migration

def T : Nat := 4000000
def early (e : Nat) := 1400000 ≤ e ∧ e ≤ 1800000
def late (p : Nat) := 2200000 ≤ p ∧ p ≤ 2600000

inductive Periods : Nat → Nat → Nat → Nat → Prop where
  | start : Periods 0 0 0 0
  | next {n h k b e p} : Periods n h k b → early e → late p → (z : Nat) →
      Periods (n + 1) (h + 3 * T + 2 * z * T) (k + 2 * T + z * T) (b + (T - e + p) + T + z * T)

end EEVDF.Migration

namespace EEVDF.Pairwise

inductive Turns (a b : Nat) : Nat → Nat → Prop where
  | start : Turns a b 0 0
  | k {i j} : Turns a b i j → i * a ≤ j * b → Turns a b (i + 1) j
  | peer {i j} : Turns a b i j → j * b ≤ i * a → Turns a b i (j + 1)

inductive Root : Nat → Nat → Prop where
  | start : Root 0 0
  | k {i j} : Root i j → i * 84210 < j * 42104 → Root (i + 1) j
  | group {i j} : Root i j → j * 42104 ≤ i * 84210 → Root i (j + 1)

def first (j : Nat) := (j + 1) / 2
def second (j : Nat) := j / 2

end EEVDF.Pairwise

namespace EEVDF.Dynamic

inductive Pair (Q : Nat) : Nat → Nat → Nat → Nat → Prop where
  | start : Pair Q 0 0 0 0
  | kRun {k b v j t u} : Pair Q k b v j → u ≤ t → Pair Q (k + t) b v (j + u)
  | bRun {k b v j t} : Pair Q k b v j → v ≤ k → t ≤ Q → Pair Q k (b + t) (v + t) j
  | place {k b v j w} : Pair Q k b v j → v ≤ w → w ≤ k → Pair Q k b w j

end EEVDF.Dynamic

namespace EEVDF.Linux

def Q : Nat := 4000000
def R : Nat := 2800000
def D : Nat := 273066666
def S : Nat := 191146666

def kTag (half : Bool) (h : Nat) := h * Q + if half && h == 0 then R / 2 else R
def peerTag (half : Bool) (p : Nat) := p * D + if half && p == 0 then S / 2 else S

def total (h p a : Nat) := 1024 * (h * Q) + 15 * (32 * (p * D) + a * D)
def kReady (h p a : Nat) := 1504 * (h * Q) ≤ total h p a
def pReady (h p a : Nat) := 1504 * (p * D) ≤ total h p a

def winK (b : Bool) (h p a : Nat) :=
  kReady h p a ∧ (pReady h p a → kTag b h ≤ peerTag b p)
def winP (b : Bool) (h p a : Nat) :=
  pReady h p a ∧ (kReady h p a → peerTag b p ≤ kTag b h)

inductive Prefix (b : Bool) : Nat → Nat → Nat → Prop
  | start : Prefix b 0 0 0
  | heavy {h p a} : Prefix b h p a → a < 32 → winK b h p a → Prefix b (h + 1) p a
  | peer {h p a} : Prefix b h p a → a < 32 → winP b h p a → Prefix b h p (a + 1)
  | reset {h p} : Prefix b h p 32 → Prefix b h (p + 1) 0

def zeroAt (h p : Nat) := total h p 32 / 1504

end EEVDF.Linux

namespace EEVDF.Three

inductive Client
  | K | A | B
deriving DecidableEq, Repr
open Client

structure State where
  k : Nat
  a : Nat
  b : Nat
deriving DecidableEq, Repr

def clock (s : State) := s.k + s.a + s.b

def serve (s : State) : Client → State
  | K => { s with k := s.k + 1 }
  | A => { s with a := s.a + 1 }
  | B => { s with b := s.b + 1 }

structure Head where
  v : Nat
  r : Nat
  u : Nat

-- A head records service at arrival, announced length and actual length.
def head (p h : Nat) (s : State) : Client → Head
  | K => ⟨s.k, 1, 1⟩
  | A => if s.a < 2 * (p + h) + 1 then ⟨0, 2 * (p + h) + 1, 2 * (p + h) + 1⟩ else ⟨s.a, 1, 1⟩
  | B => if s.b < 2 * p + 1 then ⟨0, 2 * (p + h) + 2, 2 * p + 1⟩
         else if s.b < 2 * p + 1 + h then ⟨s.b, 1, 1⟩
         else ⟨2 * p + 1 + h + 2 * ((s.b - (2 * p + 1 + h)) / 2), 2, 2⟩

def service (s : State) : Client → Nat
  | K => s.k
  | A => s.a
  | B => s.b

def eligible (p h : Nat) (s : State) (i : Client) :=
  3 * (head p h s i).v ≤ clock s

def due (p h : Nat) (s : State) (i : Client) :=
  (head p h s i).v + (head p h s i).r

def wins (p h : Nat) (s : State) (i : Client) :=
  eligible p h s i ∧ ∀ j, j ≠ i → eligible p h s j → due p h s i < due p h s j

inductive Forced (p h : Nat) : State → Prop
  | start : Forced p h ⟨0, 0, 0⟩
  | step {s : State} {i : Client} : Forced p h s → wins p h s i → Forced p h (serve s i)

end EEVDF.Three

namespace EEVDF.Summary

abbrev Family := Nat → Nat → Prop

def Admits (F : Family) (p q : Nat) : Prop :=
  ∃ c, ∀ k b, F k b → q * b ≤ p * k + c

-- Endpoint prefixes need only agree on the observation family.
def intervals (P : Family) : Family := fun u v =>
  ∃ i j, P i j ∧ P (i + u) (j + v)

def child (firstChild : Bool) : Family := fun k b =>
  ∃ j, Pairwise.Root k j ∧ b = if firstChild then Pairwise.first j else Pairwise.second j

def directed : Family := fun k b => ∃ n h, Migration.Periods n h k b

def rotation (firstResident : Bool) : Family := fun k b =>
  ∃ n x y z r, Automatic.counts n = (x, y, z) ∧ r < 44 ∧
    k = x + (r + 1) / 2 ∧
    b = if firstResident then y + (min r 22) / 2 + (r - 22)
      else z + min r 22 + (r - 22) / 2

def stationary (n D : Nat) : Family := fun k b =>
  ∃ s u m H, Automatic.Burst n s ∧ Automatic.Checks s m u ∧
    Automatic.localShare u.1 H k D ∧ Automatic.localShare u.2 H b D

end EEVDF.Summary
