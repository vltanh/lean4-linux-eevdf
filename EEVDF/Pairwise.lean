import Std

/-! Service in the integer scheduling model. No assumptions on equal-tag
tie breaks in Turns. Units are grants in the fixed-charge part. -/
namespace EEVDF.Pairwise

inductive Turns (a b : Nat) : Nat → Nat → Prop where
  | start : Turns a b 0 0
  | k {i j} : Turns a b i j → i*a ≤ j*b → Turns a b (i+1) j
  | peer {i j} : Turns a b i j → j*b ≤ i*a → Turns a b i (j+1)

theorem progress (a b n : Nat) : ∃ i j, Turns a b i j ∧ i+j=n := by
  induction n with
  | zero => exact ⟨0,0,.start,rfl⟩
  | succ n ih =>
    obtain ⟨i,j,h,e⟩ := ih
    rcases Nat.le_total (i*a) (j*b) with r|r
    · exact ⟨_,_,.k h r,by omega⟩
    · exact ⟨_,_,.peer h r,by omega⟩

theorem tagBound {i j a b : Nat} (h : Turns a b i j) :
    i*a ≤ j*b+a ∧ j*b ≤ i*a+b := by
  induction h with
  | start => simp
  | k _ _ ih => rw [Nat.succ_mul]; omega
  | peer _ _ ih => rw [Nat.succ_mul]; omega

-- At a balanced horizon the number of grants is forced. m,n can be
-- any positive common-return counts or their multiples.
theorem exactCounts {i j m n a b : Nat} (ha : 0 < a) (hb : 0 < b)
    (p : Turns a b i j) (len : i+j=m+n) (equal : m*a=n*b) :
    i=m ∧ j=n := by
  have t := tagBound p
  rcases Nat.lt_trichotomy i m with h|h|h
  · have u := Nat.mul_le_mul_right a (show i+1 ≤ m by omega)
    have v := Nat.mul_le_mul_right b (show n+1 ≤ j by omega)
    rw [Nat.succ_mul] at u v
    omega
  · omega
  · have u := Nat.mul_le_mul_right a (show m+1 ≤ i by omega)
    have v := Nat.mul_le_mul_right b (show j+1 ≤ n by omega)
    rw [Nat.succ_mul] at u v
    omega

theorem noCap {a b x y : Nat} (ha : 0<a) (hb : 0<b) (bias : b*y < a*x)
    (C : Nat) : ∃ i j, Turns a b i j ∧ i*y+C < j*x := by
  obtain ⟨i,j,p,h⟩ := progress a b ((C+1)*b+(C+1)*a)
  have eq : (C+1)*b*a = (C+1)*a*b := by
    rw [Nat.mul_assoc,Nat.mul_comm b a,← Nat.mul_assoc]
  obtain ⟨rfl,rfl⟩ := exactCounts ha hb p h eq
  refine ⟨_,_,p,?_⟩
  rw [Nat.mul_assoc, Nat.mul_assoc]
  have t := Nat.mul_le_mul_left (C+1) (show b*y+1 ≤ a*x by omega)
  rw [Nat.mul_add,Nat.mul_one] at t
  omega

-- For the other orientation all intervals are bounded. Use the
-- virtual gap at both endpoints, then multiply by the weight comparison.
theorem intervalBound {a b x y i j u v : Nat}
    (p : Turns a b i j) (q : Turns a b (i+u) (j+v))
    (bias : a*x ≤ b*y) :
    v*x*b ≤ u*y*b + (a+b)*x := by
  have lo := tagBound p
  have hi := tagBound q
  rw [Nat.add_mul,Nat.add_mul] at hi
  have d : v*b ≤ u*a+(a+b) := by omega
  have t := Nat.mul_le_mul_right x d
  rw [Nat.add_mul,Nat.mul_assoc u,Nat.mul_assoc v, Nat.mul_comm b x] at t
  have s := Nat.mul_le_mul_left u bias
  rw [Nat.mul_assoc v,Nat.mul_assoc u,Nat.mul_comm y b]
  omega

theorem flatExample (C : Nat) :
    ∃ i j, Turns 4000000 4995121 i j ∧ i*820+C < j*1024 :=
  noCap (by decide) (by decide) (by decide) C

theorem splitExample (C : Nat) :
    ∃ i j, Turns 4995121 4995120 i j ∧ i+C < j := by
  simpa using noCap (a:=4995121) (b:=4995120) (x:=1) (y:=1)
    (by decide) (by decide) (by decide) C

def groupCharge (w : Nat) := 4000000 * (4294967295 / w) / 4194304

theorem conversions :
    4750*1024/100=48640 ∧ 9500*1024/100=97280 ∧
    groupCharge 48640=84210 ∧ groupCharge 97280=42104 ∧
    4000000*5237765/4194304=4995121 ∧ 2*(2000000*5237765/4194304)=4995120 :=
  by decide

theorem hierarchy {i j u v n : Nat}
    (top : Turns 84210 42104 i j) (localPair : Turns 4000000 4000000 u v)
    (account : u+v=j) (len : i+j=126314*n) :
    i=42104*n ∧ u=42105*n ∧ v=42105*n ∧ u=i+n := by
  obtain ⟨e,f⟩ := exactCounts (m:=42104*n) (n:=84210*n)
    (by decide) (by decide) top (by omega) (by omega)
  obtain ⟨g,h⟩ := exactCounts (m:=42105*n) (n:=42105*n)
    (by decide) (by decide) localPair (by omega) rfl
  omega

theorem hierarchicalNoCap (C : Nat) :
    ∃ i j u v, Turns 84210 42104 i j ∧ Turns 4000000 4000000 u v ∧
      u+v=j ∧ i+C < u := by
  obtain ⟨i,j,p,e⟩ := progress 84210 42104 (126314*(C+1))
  obtain ⟨u,v,q,f⟩ := progress 4000000 4000000 j
  have t := hierarchy p q f e
  exact ⟨i,j,u,v,p,q,f,by omega⟩

-- Gap at a local selection, with arbitrary positive virtual increments.
-- The new coordinate is never above the least old value plus the
-- largest deadline offset plus the largest overrun.
theorem spread {v d low s o next : Int}
    (win : d ≤ low+s) (endGrant : next ≤ d+o) (mono : v ≤ next) :
    v ≤ low+s+o ∧ next ≤ low+s+o := by omega

-- For an arbitrary finite hierarchy, rates and error bounds compose
-- along a path. Products are kept scaled by a positive denominator.
theorem compose {n x y a b p q e f : Nat}
    (localBound : q*y ≤ p*x+f) (up : b*x ≤ a*n+e) :
    b*q*y ≤ p*a*n + p*e + b*f := by
  have h := Nat.mul_le_mul_left b localBound
  have t := Nat.mul_le_mul_left p up
  rw [Nat.mul_add,← Nat.mul_assoc b p, Nat.mul_comm b p,Nat.mul_assoc] at h
  rw [Nat.mul_add,← Nat.mul_assoc p a] at t
  rw [Nat.mul_assoc b q]
  omega

end EEVDF.Pairwise

namespace EEVDF.Pairwise

-- The root gives the heavier group priority on equality. Its nice-0
-- children alternate starting with the first, even across interruptions.
inductive Root : Nat → Nat → Prop where
  | start : Root 0 0
  | k {i j} : Root i j → i*84210 < j*42104 → Root (i+1) j
  | group {i j} : Root i j → j*42104 ≤ i*84210 → Root i (j+1)

theorem rootProgress (n : Nat) : ∃ i j, Root i j ∧ i+j=n := by
  induction n with
  | zero => exact ⟨0,0,.start,rfl⟩
  | succ n ih =>
    obtain ⟨i,j,h,e⟩ := ih
    rcases Nat.lt_or_ge (i*84210) (j*42104) with a|a
    · exact ⟨_,_,.k h a,by omega⟩
    · exact ⟨_,_,.group h a,by omega⟩

theorem rootRange {i j : Nat} (t : Root i j) :
    i*84210 < j*42104+84210 ∧ j*42104 ≤ i*84210+42104 := by
  induction t <;> omega

def first (j : Nat) := (j+1)/2
def second (j : Nat) := j/2

theorem correctedCap {i j u v : Nat} (s : Root i j) (t : Root u v) :
    first v*42104+i*42105 ≤ first j*42104+u*42105+84208 ∧
    second v*42104+i*42105 ≤ second j*42104+u*42105+84208 := by
  have a := rootRange s
  have b := rootRange t
  unfold first second
  omega

-- In each case the heavy group is chosen three times consecutively.
-- One child receives two ticks while the singleton receives none.
theorem correctedSharp :
    (∃ i j, Root i j ∧ Root i (j+3) ∧ first (j+3) = first j + 2) ∧
    (∃ i j, Root i j ∧ Root i (j+3) ∧ second (j+3) = second j + 2) := by
  constructor
  · obtain ⟨i,j,t,h⟩ := rootProgress 126312
    have a := rootRange t
    have hj : j=84208 := by omega
    refine ⟨i,j,t,.group (.group (.group t (by omega)) (by omega)) (by omega),?_⟩
    rw [hj]
    decide
  · obtain ⟨i,j,t,h⟩ := rootProgress 63155
    have a := rootRange t
    have hj : j=42103 := by omega
    refine ⟨i,j,t,.group (.group (.group t (by omega)) (by omega)) (by omega),?_⟩
    rw [hj]
    decide

end EEVDF.Pairwise
