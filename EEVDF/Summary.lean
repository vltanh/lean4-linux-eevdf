import EEVDF.Automatic
import EEVDF.Pairwise
import EEVDF.Migration
import EEVDF.Linux
import EEVDF.Dynamic
import EEVDF.Fluid
import EEVDF.Counterexample

/-!
# Scope of service bounds

An observation is a pair of nonnegative service increments, in the order
(target K, peer B). For ratio p/q, q > 0, all bounds use the integer
score q * B - p * K. Units are local to each model. The witnesses are
families of finite observations. Linux source correspondence and the
finite return of the load tracker are verified separately from Lean.
-/

namespace EEVDF.Summary

abbrev Family := Nat → Nat → Prop

def Admits (F : Family) (p q : Nat) : Prop :=
  ∃ c, ∀ k b, F k b → q*b ≤ p*k+c

-- A uniform upper bound at a/d and arbitrarily large exact blocks
-- together determine the least admissible multiplier.
theorem threshold {F : Family} {a d : Nat} (hd : 0 < d)
    (upper : Admits F a d) (blocks : ∀ n, F (d*n) (a*n)) (p q : Nat) :
    Admits F p q ↔ q*a ≤ p*d := by
  constructor
  · rintro ⟨c,h⟩
    have t := h _ _ (blocks (c+1))
    rw [← Nat.mul_assoc, ← Nat.mul_assoc] at t
    apply Classical.byContradiction
    intro bad
    have z := Nat.mul_le_mul_right (c+1) (show p*d+1 ≤ q*a by omega)
    rw [Nat.add_mul,Nat.one_mul] at z
    omega
  · intro bias
    obtain ⟨c,h⟩ := upper
    refine ⟨q*c,?_⟩
    intro k b obs
    have u := Nat.mul_le_mul_left q (h k b obs)
    have v := Nat.mul_le_mul_right k bias
    have w := Nat.mul_le_mul_right (q*c) (show 1 ≤ d by omega)
    rw [Nat.mul_left_comm q d b, Nat.mul_add, ← Nat.mul_assoc q a k] at u
    rw [Nat.mul_comm p d, Nat.mul_assoc d p] at v
    rw [Nat.one_mul] at w
    apply Nat.le_of_mul_le_mul_left _ hd
    rw [Nat.mul_add]
    omega

-- Endpoint pairs may come from different valid prefixes. A bound
-- on this larger family applies to every interval of the same path.
def intervals (P : Family) : Family := fun u v =>
  ∃ i j, P i j ∧ P (i+u) (j+v)

theorem flat {a d : Nat} (ha : 0 < a) (hd : 0 < d) (p q : Nat) :
    Admits (intervals (Pairwise.Turns a d)) p q ↔ q*a ≤ p*d := by
  apply threshold (a:=a) hd
  · refine ⟨a+d,?_⟩
    rintro k b ⟨i,j,s,t⟩
    have lo := Pairwise.tagBound s
    have hi := Pairwise.tagBound t
    rw [Nat.add_mul,Nat.add_mul] at hi
    rw [Nat.mul_comm d b,Nat.mul_comm a k]
    omega
  · intro n
    obtain ⟨i,j,h,e⟩ := Pairwise.progress a d (d*n+a*n)
    have eq : d*n*a = a*n*d := by
      rw [Nat.mul_comm d n,Nat.mul_comm a n,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_comm d a]
    obtain ⟨hi,hj⟩ := Pairwise.exactCounts ha hd h e eq
    subst i j
    exact ⟨0,0,.start,by simpa using h⟩

-- The fixed hierarchy with the heavy group winning root ties.
def child (firstChild : Bool) : Family := fun k b =>
  ∃ j, Pairwise.Root k j ∧ b = if firstChild then Pairwise.first j else Pairwise.second j

theorem tree (firstChild : Bool) (p q : Nat) :
    Admits (intervals (child firstChild)) p q ↔ q*42105 ≤ p*42104 := by
  apply threshold (a:=42105) (d:=42104) (by decide)
  · refine ⟨84208,?_⟩
    rintro k b ⟨i,j,⟨s,hs,e⟩,⟨t,ht,f⟩⟩
    have bounds := Pairwise.correctedCap hs ht
    cases firstChild <;> simp at e f <;> omega
  · intro n
    obtain ⟨i,j,t,len⟩ := Pairwise.rootProgress (126314*n)
    have range := Pairwise.rootRange t
    have ik : i=42104*n := by omega
    have jb : j=84210*n := by omega
    refine ⟨0,0,⟨0,.start,?_⟩,⟨j,?_,?_⟩⟩
    · cases firstChild <;> decide
    · simpa [ik] using t
    · cases firstChild <;> simp [Pairwise.first,Pairwise.second] <;> omega

-- Aggregate service in complete directed cycles. A sparse path can
-- have arbitrarily many extra balanced pairs within these cycles.
def directed : Family := fun k b => ∃ n h, Migration.Periods n h k b

theorem forcedMoves (p q : Nat) :
    Admits directed p q ↔ q*9200000 ≤ p*8000000 := by
  apply threshold (a:=9200000) (d:=8000000) (by decide)
  · refine ⟨0,?_⟩
    rintro k b ⟨n,h,t⟩
    have d := (Migration.growth t).2.1
    have lower : 8000000*n ≤ k := by
      clear d
      induction t with
      | start => decide
      | next _ _ _ z ih => unfold Migration.T; omega
    omega
  · exact fun n => ⟨n,_,Migration.realize n⟩

-- After an automatic move, X alternates with the first resident
-- for 22 ticks, then with the other for 22. These are all tick
-- prefixes, including partial visits at either end of an interval.
def rotation (firstResident : Bool) : Family := fun k b =>
  ∃ n x y z r, Automatic.counts n=(x,y,z) ∧ r<44 ∧
    k=x+(r+1)/2 ∧
    b=if firstResident then y+(min r 22)/2+(r-22)
      else z+min r 22+(r-22)/2

theorem mobile (firstResident : Bool) (p q : Nat) :
    Admits (intervals (rotation firstResident)) p q ↔ q*33 ≤ p*22 := by
  apply threshold (a:=33) (d:=22) (by decide)
  · refine ⟨44*22,?_⟩
    rintro k b ⟨i,j,⟨n,x,y,z,r,h,a,e,f⟩,⟨m,l,u,v,s,t,c,g,d⟩⟩
    rw [Automatic.turns] at h t
    simp only [Prod.mk.injEq] at h t
    cases firstResident <;> simp only [Bool.false_eq_true, if_true, if_false] at f d <;> omega
  · intro n
    have step (m : Nat) : rotation firstResident (22*m) (33*m) := by
      refine ⟨m,_,_,_,0,Automatic.turns m,by decide,by simp,?_⟩
      cases firstResident <;> simp
    exact ⟨0,0,by simpa using step 0,by simpa using step n⟩

-- All service increments satisfying the two queue estimates after
-- the burst, including an arbitrary number of subsequent checks.
def stationary (n D : Nat) : Family := fun k b =>
  ∃ s u m H, Automatic.Burst n s ∧ Automatic.Checks s m u ∧
    Automatic.localShare u.1 H k D ∧ Automatic.localShare u.2 H b D

theorem fixedQueues {n : Nat} (hn : n=11 ∨ n=24) (D p q : Nat) :
    Admits (stationary n D) p q ↔ q*7 ≤ p*6 := by
  have shape : Automatic.ideal n=(7,6) ∨ Automatic.ideal n=(14,12) := by
    rcases hn with rfl|rfl
    · exact Or.inl Automatic.splits.1
    · exact Or.inr Automatic.splits.2
  apply threshold (a:=7) (d:=6) (by decide)
  · refine ⟨13*D,?_⟩
    rintro k b ⟨s,u,m,H,t,checks,h,l⟩
    have eq := (Automatic.fixed t hn checks).trans (Automatic.allForks t (by omega))
    rcases shape with a|a <;> rw [eq,a] at h l <;>
      simp only [Automatic.localShare] at h l <;> omega
  · intro m
    have burst := Automatic.reachable n (by omega)
    rcases shape with a|a
    · refine ⟨_,_,0,42*m,burst,.start _,?_,?_⟩ <;> rw [a] <;>
        simp only [Automatic.localShare] <;> omega
    · refine ⟨_,_,0,84*m,burst,.start _,?_,?_⟩ <;> rw [a] <;>
        simp only [Automatic.localShare] <;> omega

-- The same proposed cap fails in all five reduced families.
theorem equalShareFails (D : Nat) (side : Bool) :
    ¬ Admits (intervals (rotation side)) 1 1 ∧
    ¬ Admits (stationary 11 D) 1 1 ∧ ¬ Admits (stationary 24 D) 1 1 ∧
    ¬ Admits directed 1 1 ∧ ¬ Admits (intervals (child side)) 1 1 := by
  rw [mobile,fixedQueues (Or.inl rfl),fixedQueues (Or.inr rfl),forcedMoves,tree]
  decide

-- The two directions of exact spectrum equality. The lower and
-- upper estimates hold for every valid prefix, with either initial rule.
theorem roundRange (half : Bool) (start L : Nat) (h : 1 ≤ start) :
    (∃ p k, start ≤ p ∧ p < start+2000000 ∧ Linux.Prefix half k p 32 ∧
      Linux.zeroAt k p - k*Linux.Q = L) ↔ 25761702 ≤ L ∧ L ≤ 27038297 := by
  constructor
  · rintro ⟨p,k,lo,_,s,e⟩
    have low := (Linux.everyRound s).1
    have high := Linux.afterStartup s (by omega)
    omega
  · rintro ⟨lo,hi⟩
    obtain ⟨p,a,b,⟨k,t⟩,all⟩ := Linux.spectrum half start L h lo hi
    exact ⟨p,k,a,b,t,all k t⟩

-- The observed-runnable score can grow while the two services are
-- equal at every cycle boundary. GPS receives the same periodic jobs
-- and gives K exactly half the capacity there.
theorem twoReferences (Q n : Nat) :
    ∃ k b v j, Dynamic.Pair Q k b v j ∧ k+b=2*n*Q ∧
      b-j=n*Q ∧ 2*k=k+b := by
  exact ⟨_,_,_,_,Dynamic.cycles Q n,by rw [Nat.mul_assoc]; omega,by omega,by omega⟩

-- In the original actual-use recurrence, a single refund can be
-- arbitrarily small relative to the announcement while the *same*
-- forced request exceeds both a service and a completion allowance.
theorem refund (c d : Nat) :
    ∃ p h s, 4 ≤ h ∧ d*(2*h+1) < 2*(p+h)+2 ∧
      Three.Forced p h s ∧ Three.wins p h s .K ∧
      Three.clock s = 3*s.k+h ∧
      Three.clock (Three.serve s .K)+2 = 3*Three.due p h s .K+h ∧
      3*c < h ∧ c+2 < h := by
  let h := 3*c+4
  let p := d*(2*h+1)
  have t := Three.violation p h (by unfold h; omega)
  refine ⟨p,h,Three.atRun p h h,?_,?_,t.1,t.2.1,t.2.2.2.1,t.2.2.2.2.1,?_,?_⟩
  all_goals simp only [p, h] <;> omega

end EEVDF.Summary
