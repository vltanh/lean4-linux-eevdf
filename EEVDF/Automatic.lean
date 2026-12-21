import Std

/-! Default load comparison on a flat symmetric scheduling domain.
The C-to-arithmetic reduction and recurrence for the PELT error are
in the paper. This file checks their invariant, every allowed fork
decision, repetition of the balance guard and divergence of service. -/
namespace EEVDF.Automatic

-- E and E' bound absolute error in a raw sum. The short case is
-- one floor, the long case allows two floors and stronger decay.
theorem peltStep {w e f : Nat} (hw : 1024 ≤ w) (h : e ≤ 48*w)
    (step : 1000*f ≤ 979*e+1000*(w+1) ∨ 2*f ≤ e+4*(w+1)) :
    f ≤ 48*w := by omega

def low (n : Nat) := 1023*n - 1
def high (n : Nat) := 1025*n + 1
def band (n x : Nat) := low n ≤ x ∧ x ≤ high n

theorem rawBand {n : Nat} (hn : 1 ≤ n ∧ n ≤ 14) :
    48*(1024*n) < 46718*(n+1) := by omega

-- Work in raw numerator units around the ideal w*divider.
theorem quotientBand {n d value : Nat} (hn : 1 ≤ n ∧ n ≤ 14)
    (hd : 46718 ≤ d) (hlo : 1024*n*d ≤ value + 48*(1024*n))
    (hhi : value ≤ 1024*n*d + 48*(1024*n)) : band n (value/d) := by
  have hp : 0<d := by omega
  have m := Nat.mul_le_mul_left (n+1) hd
  rw [Nat.mul_comm (n+1) 46718] at m
  have r := rawBand hn
  constructor
  · apply (Nat.le_div_iff_mul_le hp).mpr
    have a : low n+(n+1)=1024*n := by unfold low; omega
    have t := congrArg (fun x => x*d) a
    dsimp at t
    rw [Nat.add_mul] at t
    omega
  · have a : high n=1024*n+(n+1) := by unfold high; omega
    have s : value/d < high n := by
      apply (Nat.div_lt_iff_lt_mul hp).mpr
      rw [a,Nat.add_mul]
      omega
    omega

abbrev State := Nat × Nat
def next (s : State) (x y : Nat) : State :=
  if 100*x ≤ 117*y then (s.1+1,s.2) else (s.1,s.2+1)
def ideal : Nat → State
  | 0 => (1,1)
  | n+1 => let s := ideal n; next s s.1 s.2

def robust (s : State) : Bool :=
  if 100*s.1 ≤ 117*s.2 then decide (100*high s.1 ≤ 117*low s.2)
  else decide (117*high s.2 < 100*low s.1)

theorem forkTable : ∀ n : Fin 24, robust (ideal n.val) = true := by decide

theorem forced {s : State} {x y : Nat} (h : robust s = true)
    (a : band s.1 x) (b : band s.2 y) :
    next s x y = next s s.1 s.2 := by
  unfold band at a b
  unfold robust at h
  unfold next
  split at h <;> simp at h <;> split <;> first | rfl | omega

inductive Burst : Nat → State → Prop where
  | warm : Burst 0 (1,1)
  | fork {n s x y} : Burst n s → band s.1 x → band s.2 y → Burst (n+1) (next s x y)

theorem allForks {n : Nat} {s : State} (h : Burst n s) (hn : n≤24) :
    s=ideal n := by
  induction h with
  | warm => rfl
  | @fork n s x y prev a b ih =>
    have t := ih (by omega)
    subst s
    exact forced (forkTable ⟨n,by omega⟩) a b

theorem reachable (n : Nat) (hn : n≤24) : Burst n (ideal n) := by
  induction n with
  | zero => exact .warm
  | succ n ih =>
    have h (a : Nat) : band a (1024*a) := by unfold band low high; omega
    have t := Burst.fork (ih (by omega)) (h (ideal n).1) (h (ideal n).2)
    rw [forced (forkTable ⟨n,by omega⟩) (h _) (h _)] at t
    exact t

theorem splits : ideal 11=(7,6) ∧ ideal 24=(14,12) := by decide

def still (s : State) : Prop :=
  ∀ x y, band s.1 x → band s.2 y → 100*x ≤ 117*y ∧ 100*y ≤ 117*x

theorem stable {n : Nat} {s : State} (h : Burst n s) (hn : n=11 ∨ n=24) :
    still s := by
  rw [allForks h (by omega)]
  rcases hn with rfl | rfl
  · rw [splits.1]
    unfold still band low high
    simp
    omega
  · rw [splits.2]
    unfold still band low high
    simp
    omega

-- The alternative state is left arbitrary if the comparison passes
-- the trigger threshold in either direction.
inductive Checks : State → Nat → State → Prop where
  | start (s) : Checks s 0 s
  | pass {s t u n x y} : Checks s n t → band t.1 x → band t.2 y →
      (100*x ≤ 117*y → 100*y ≤ 117*x → u=t) → Checks s (n+1) u

theorem fixed {s u : State} {n m : Nat} (b : Burst n s) (hn : n=11 ∨ n=24)
    (c : Checks s m u) : u=s := by
  have h := stable b hn
  clear b hn
  induction c with
  | start => rfl
  | pass _ a d g ih =>
    rw [ih] at a d g
    exact g (h _ _ a d).1 (h _ _ a d).2

-- No overloaded singleton, no sibling-count bypass and no final
-- source selection in the ordinary symmetric, non-misfit case.
theorem separated (src dst : Nat) (h : src=1) :
    ¬ (1<src) ∧ ¬ (1<src-dst) ∧ src=1 := by omega

-- If a queue of q busy peers delivers H, one tracked service lies
-- within D of H/q. The companion paper proves this using tag spread.
def localShare (q H A D : Nat) := q*A ≤ H+q*D ∧ H ≤ q*A+q*D

-- A bound on the change of pairwise tags gives the needed local
-- estimate by summing over all residents of the queue.
theorem fromSpread (xs : List Nat) (a d : Nat)
    (h : ∀ v ∈ xs, v ≤ a+d ∧ a ≤ v+d) : localShare xs.length xs.sum a d := by
  unfold localShare
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    rw [List.length_cons,List.sum_cons,Nat.succ_mul,Nat.succ_mul]
    omega

theorem rate {s : State} {n H B K D : Nat} (b : Burst n s)
    (hn : n=11 ∨ n=24) (light : localShare s.2 H B D)
    (heavy : localShare s.1 H K D) :
    let p := if n=11 then 42 else 84
    H+p*K ≤ p*B+2*p*D ∧ p*B ≤ H+p*K+2*p*D := by
  have t := allForks b (by omega)
  subst s
  rcases hn with rfl | rfl
  · rw [splits.1] at light heavy
    simp [localShare] at *
    omega
  · rw [splits.2] at light heavy
    simp [localShare] at *
    omega

theorem beatsCap {s : State} {n H B K D C : Nat} (b : Burst n s)
    (hn : n=11 ∨ n=24) (light : localShare s.2 H B D)
    (heavy : localShare s.1 H K D) (long : 84*(C+2*D)<H) :
    K+C < B := by
  have h := rate b hn light heavy
  dsimp at h
  split at h <;> omega

end EEVDF.Automatic

namespace EEVDF.Automatic

-- The moving job trails its current resident by e. After one grant
-- it is ahead. After two the relative tags repeat. A transfer from
-- the two-task queue to a singleton preserves the gap exactly.
theorem pairStep {e v z : Nat} (h : 0<e ∧ e<4000000) (p : e%2=0)
    (hz : e≤z) :
    v<v+e ∧ v+e<v+4000000 ∧
    v+4000000<v+e+4000000 ∧
    (v+4000000+(v+e+4000000))/2-(v+4000000)=e/2 ∧
    z-2*(e/2)+e=z ∧ z-2*(e/2)<z := by omega

theorem retry {cost budget : Nat} (c : 1022 ≤ cost ∧ cost ≤ 1023)
    (b : 511 ≤ budget ∧ budget ≤ 512) :
    budget<cost ∧ cost/2≤budget := by omega

-- A starts after simultaneous idle checks at time zero. B starts
-- just after CPU 1's last idle check at 263. Busy checks are every
-- 15 ticks until X arrives. Neither CPU is due at the origin.
theorem warmClocks (r : Nat) (h : 8 ≤ r ∧ r ≤ 20 ∧ r%2 = 0) :
    let start := 1305-r
    let a := 15-start%15
    let b := 15-(start-263)%15
    0 < start%15 ∧ 0 < (start-263)%15 ∧
    (a=r ∨ a+15=r) ∧ b+7=r := by
  dsimp
  omega

-- Relative due times at a transfer boundary in order shared, singleton.
-- A balanced visit backs off to 15, a failed attempt retries after 7.
-- At 22 the shared side is visited first, then the singleton succeeds.
def nextDue (due : Nat × Nat) : Nat × Nat :=
  let a := due.1+15
  let b := due.2+7
  (b+7-b, a+15-b)

theorem clocks :
    7+15=22 ∧ 15+7=22 ∧ nextDue (7,15)=(7,15) := by decide

-- Counts from a transfer boundary, first CPU shared at first.
-- These grants are projected from the repeated return in cycle.py.
def counts : Nat → Nat × Nat × Nat
  | 0 => (0,0,0)
  | n+1 => let (x,a,b) := counts n; (x+22,a+33,b+33)

theorem turns (n : Nat) : counts n=(22*n,33*n,33*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [counts,ih]
    simp only [Nat.mul_succ]

theorem certificatePeriod :
    49450-4394=45056 ∧ 45056=2048*22 ∧
    counts 1024=(22528,33792,33792) ∧
    (45056*4000000)%1048576=0 := by
  rw [turns]
  decide

theorem rotationNoCap (C : Nat) :
    ∃ n x a b, counts n=(x,a,b) ∧ x+C<a ∧ x+C<b ∧
      4*(a-x)=44*n ∧ 4*(b-x)=44*n := by
  refine ⟨C+1,_,_,_,turns (C+1),?_⟩
  omega

-- Any pair of load readings in [1022*n,1026*n] that the threshold
-- accepts has a small occupancy difference. This yields the sharp
-- rates for stationary states certified by the overload comparison.
theorem stationary {a d x y : Nat}
    (lo : 1022*(a+d) ≤ x) (hi : y ≤ 1026*a) (noPull : 100*x ≤ 117*y) :
    1000*d ≤ 175*a ∧ (1 ≤ d → 6 ≤ a) ∧ (2 ≤ d → 12 ≤ a) ∧
    (4 ≤ d → 23 ≤ a) := by omega

end EEVDF.Automatic
