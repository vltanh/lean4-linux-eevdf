import Std
namespace EEVDF.Migration

def T : Nat := 4000000
def R : Nat := 2800000
def renew (v d : Nat) := if v < d then d else v+R
def saved (k b : Nat) : Int := ((k+b)/2 : Nat) - (b : Int)
def early (e : Nat) := 1400000 ≤ e ∧ e ≤ 1800000
def late (p : Nat) := 2200000 ≤ p ∧ p ≤ 2600000

-- B leaves at e and returns at T+p. k and d are the coordinates of
-- K and the empty queue's origin at the start. B's zero solo lag
-- sets it to K's coordinate on return. The inequalities certify both
-- strict tick choices and the relative deadlines on reentry.
theorem phase {e p : Nat} (k d : Nat) (he : early e) (hp : late p) :
    let kt := k+T
    let bt := d+(T-e)
    let joinK := kt+p
    let joinB := bt+p
    let kd := renew kt (k+R)
    let bd := renew joinB (renew bt (d+R))
    let placed := joinK
    let placedDeadline := placed+(bd-joinB)
    renew (k+e) (k+R) = k+R ∧
    renew bt (d+R) = d+R ∧
    bd=joinB+R ∧ kd=kt+R ∧
    saved joinB joinB=0 ∧ joinK<kd ∧ kd<placedDeadline ∧
    renew (kt+T) kd = kt+T+R ∧
    placed < kt+T ∧
    renew (placed+T) placedDeadline = placed+T+R ∧
    kt+T < placed+T ∧ placed+T = kt+T+p ∧
    400000 ≤ (T-e+p+T)-2*T := by
  unfold early at he
  unfold late at hp
  simp only [renew,saved,T,R]
  rw [if_pos (show k+e < k+2800000 by omega),
      if_pos (show d+(4000000-e) < d+2800000 by omega),
      if_neg (show ¬ d+(4000000-e)+p < d+2800000 by omega),
      if_neg (show ¬ k+4000000 < k+2800000 by omega),
      if_neg (show ¬ k+4000000+4000000 < k+4000000+2800000 by omega)]
  split <;> omega

theorem negativeAtExit {e p : Nat} (k : Nat) (he : early e) (hp : late p) :
    -600000 ≤ saved (k+e) (k+p) ∧ saved (k+e) (k+p) ≤ -200000 := by
  unfold early at he
  unfold late at hp
  unfold saved
  omega

-- Any further pair of shared ticks repeats the translated boundary.
theorem extraPair {p : Nat} (k : Nat) (hp : late p) :
    k < k+p ∧ k+p < k+T ∧ k+T < k+p+T ∧ (k+p+T)-(k+T)=p := by
  unfold late at hp
  unfold T
  omega

-- n periods, elapsed calendar time, K service, B service. Any finite
-- number of extra pairs is permitted in each period.
inductive Periods : Nat → Nat → Nat → Nat → Prop where
  | start : Periods 0 0 0 0
  | next {n h k b e p} : Periods n h k b → early e → late p → (z : Nat) →
      Periods (n+1) (h+3*T+2*z*T) (k+2*T+z*T) (b+(T-e+p)+T+z*T)

theorem growth {n h k b : Nat} (r : Periods n h k b) :
    k+400000*n ≤ b ∧ b ≤ k+1200000*n ∧ h+T*n=2*k := by
  induction r with
  | start => simp
  | next _ he hp z ih =>
    unfold early at he
    unfold late at hp
    simp only [T] at *
    omega

theorem realize (n : Nat) :
    Periods n (12000000*n) (8000000*n) (9200000*n) := by
  induction n with
  | zero => simpa using Periods.start
  | succ n ih =>
    have t := Periods.next (e:=1400000) (p:=2600000) ih (by unfold early; decide) (by unfold late; decide) 0
    simp only [T] at t
    rw [show 12000000*(n+1)=12000000*n+3*4000000+2*0*4000000 by omega,
        show 8000000*(n+1)=8000000*n+2*4000000+0*4000000 by omega,
        show 9200000*(n+1)=9200000*n+(4000000-1400000+2600000)+4000000+0*4000000 by omega]
    exact t

theorem noCap (C : Nat) :
    ∃ n h k b, Periods n h k b ∧ k+C < b := by
  refine ⟨_,_,_,_,realize (C+1),?_⟩
  omega

-- A visit consists of an alternating shared word. Every contiguous
-- part has discrepancy at most one tick either way.
inductive Alt : Nat → Nat → Bool → Prop where
  | start (first : Bool) : Alt 0 0 first
  | k {i j} : Alt i j false → Alt (i+1) j true
  | b {i j} : Alt i j true → Alt i (j+1) false

theorem visit {i j : Nat} {next : Bool} (w : Alt i j next) :
    (next = true → j ≤ i ∧ i ≤ j+1) ∧
    (next = false → i ≤ j ∧ j ≤ i+1) := by
  induction w with
  | start => simp
  | k _ h =>
    have a := h.2 rfl
    simp; omega
  | b _ h =>
    have a := h.1 rfl
    simp; omega

inductive Visits : Nat → Nat → Nat → Prop where
  | start : Visits 0 0 0
  | append {n k b i j t} : Visits n k b → Alt i j t → (solo : Nat) →
      Visits (n+1) (k+solo+i*T) (b+solo+j*T)

theorem cap {n k b : Nat} (r : Visits n k b) :
    b ≤ k+n*T ∧ k ≤ b+n*T := by
  induction r with
  | start => simp
  | @append n k b i j t _ h s ih =>
    have m := visit h
    simp only [T] at *
    cases t <;> simp at m <;> omega

theorem attainable (n : Nat) : Visits n (n*T) (2*n*T) := by
  induction n with
  | zero => simpa using Visits.start
  | succ n ih =>
    have t := Visits.append ih (.b (.start true)) T
    simp only [T] at *
    rw [show (n+1)*4000000=n*4000000+4000000+0*4000000 by omega,
        show 2*(n+1)*4000000=2*n*4000000+4000000+(0+1)*4000000 by omega]
    exact t

end EEVDF.Migration

namespace EEVDF.Migration

-- A one-entity destination unwinds a saved half difference. An empty
-- destination places at its own origin, including for nonzero lag.
def place (occupied : Bool) (origin : Nat) (lag : Int) : Int :=
  (origin : Int) - (if occupied then 2*lag else 0)

theorem placement {k d e p : Nat} (he : e%2=0) (hp : p%2=0) :
    place true (k+e) (saved (k+e) (k+p)) = (↑(k+p) : Int) ∧
    place false d (saved (k+e) (k+p)) = (d : Int) ∧
    place true (k+T+p) (saved (d+(T-e)+p) (d+(T-e)+p)) = (↑(k+T+p) : Int) := by
  simp [place,saved]
  omega

-- Period n contributes n additional alternating pairs.
theorem sparse (n : Nat) :
    ∃ h k b, Periods n h k b ∧ h=4000000*(n*n+2*n) ∧ b=k+1200000*n := by
  induction n with
  | zero => exact ⟨0,0,0,.start,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨h,k,b,t,ht,bt⟩ := ih
    refine ⟨_,_,_,Periods.next (e:=1400000) (p:=2600000) t
      (by unfold early; decide) (by unfold late; decide) n,?_⟩
    rw [show (n+1)*(n+1)=n*n+n+n+1 by
      rw [Nat.mul_succ,Nat.succ_mul]; omega]
    unfold T
    omega

-- Full rounds of m+1 identical threads on K's CPU. B is alone.
-- Units are whole ticks. In a round, each unserved tag is eligible
-- and each served tag is strictly above the mean until all are served.
theorem roundEligibility {m j : Nat} (h : j<m+1) (w : Nat) (hw : 0<w) :
    j*w<(m+1)*w :=
  Nat.mul_lt_mul_of_pos_right h hw

theorem noUniformSlope (r C : Nat) :
    ∃ m k b : Nat, b=(m+1)*k ∧ r*k+C < b := by
  refine ⟨r,C+1,(r+1)*(C+1),rfl,?_⟩
  rw [Nat.succ_mul]
  omega

end EEVDF.Migration
