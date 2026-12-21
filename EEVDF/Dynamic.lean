import Std

/-! A closed equal-weight pair at nice 0. K never blocks. Variables k,b
are cumulative charged times, v is B's virtual coordinate relative to
the common origin, j is K's service while B is runnable. Q caps a
contiguous grant from a selection of B as eligible. -/
namespace EEVDF.Dynamic

inductive Pair (Q : Nat) : Nat → Nat → Nat → Nat → Prop where
  | start : Pair Q 0 0 0 0
  | kRun {k b v j t u} : Pair Q k b v j → u ≤ t → Pair Q (k+t) b v (j+u)
  | bRun {k b v j t} : Pair Q k b v j → v ≤ k → t ≤ Q → Pair Q k (b+t) (v+t) j
  | place {k b v j w} : Pair Q k b v j → v ≤ w → w ≤ k → Pair Q k b w j

-- At eligible removal, g is the saved lag after the nonnegative clamp.
theorem restore {v k g k' : Nat} (old : v ≤ k) (saved : g ≤ (k+v)/2-v)
    (later : k ≤ k') : v ≤ k'-2*g ∧ k'-2*g ≤ k' := by omega

-- Requeueing a delayed peer either leaves its tag alone or places
-- it at K's accounted tag after clipping a strictly positive lag.
theorem delayed {v k : Nat} (clear : v < (k+v)/2) : v ≤ k := by omega

theorem invariant {Q k b v j : Nat} (p : Pair Q k b v j) :
    b ≤ v ∧ v ≤ k+Q ∧ j ≤ k := by
  induction p <;> omega

-- Twice the signed deficit is b-j. This bound holds at every prefix.
theorem quarter {Q k b v j : Nat} (p : Pair Q k b v j) :
    2*((b : Int)-j) ≤ (k : Int)+b+Q-2*j ∧
    2*((b : Int)-j) ≤ (k : Int)+b+Q := by
  have := invariant p
  omega

-- Wake is at equality, B receives Q and K then receives Q alone.
-- The source replay realizes this projection with phase 3 ms and Q = 4 ms.
theorem cycles (Q n : Nat) :
    Pair Q (n*Q) (n*Q) (n*Q) 0 := by
  induction n with
  | zero => simpa using Pair.start (Q:=Q)
  | succ n ih =>
    rw [Nat.succ_mul]
    exact Pair.kRun (Pair.bRun ih (Nat.le_refl _) (Nat.le_refl _)) (Nat.zero_le Q)

theorem sharp (Q n : Nat) :
    Pair Q (n*Q) (n*Q+Q) (n*Q+Q) 0 ∧
    2*(n*Q+Q) = n*Q+(n*Q+Q)+Q := by
  exact ⟨Pair.bRun (cycles Q n) (Nat.le_refl _) (Nat.le_refl _), by omega⟩

theorem unbounded (Q M : Nat) (positive : 0 < Q) :
    ∃ k b v j, Pair Q k b v j ∧ 2*M+j < b := by
  let n := 2*M+1
  have c := Nat.mul_le_mul_left n positive
  refine ⟨_,_,_,_,cycles Q n,?_⟩
  change n*1 ≤ n*Q at c
  unfold n at *
  omega

-- In the strict example each epoch of 12 ms consists of 2 ms joint K,
-- 3.5 ms B, 6.5 ms solo K. Drop and reinsert B at K's new coordinate.
theorem strictCycles (n : Nat) :
    Pair 4000000 (n*8500000) (n*3500000) (n*8500000) (n*2000000) ∧
    n*3500000 - n*2000000 = n*1500000 := by
  constructor
  · induction n with
    | zero => simpa using Pair.start (Q:=4000000)
    | succ n ih =>
      have a := Pair.kRun ih (Nat.le_refl 2000000)
      have b := Pair.bRun (t:=3500000) a (by omega) (by decide)
      have c := Pair.kRun b (Nat.zero_le 6500000)
      have d := Pair.place c (w:=(n+1)*8500000) (by omega) (by omega)
      simpa only [show n*8500000+2000000+6500000 = (n+1)*8500000 by omega,
        show n*3500000+3500000 = (n+1)*3500000 by omega,
        show n*2000000+2000000 = (n+1)*2000000 by omega, Nat.add_zero] using d
  · omega

-- General finite roster. All coefficients and products below
-- have been multiplied by a common denominator. An entry with service x
-- satisfies p*x ≤ a*K+u where a=p*weight ratio and u=p*error budget.
structure Entry where
  x : Int
  f : Int
  p : Int
  a : Int
  u : Int

def total (g : Entry → Int) : List Entry → Int
  | [] => 0
  | i::is => g i + total g is

theorem priceSum (xs : List Entry) (L K : Int)
    (ok : ∀ i ∈ xs, 0 ≤ i.x ∧ i.f ≤ L+i.p ∧ i.p*i.x ≤ i.a*K+i.u) :
    total (fun i => i.f*i.x) xs ≤
      L*total Entry.x xs + total Entry.a xs*K + total Entry.u xs := by
  induction xs with
  | nil => simp [total]
  | cons i xs ih =>
    obtain ⟨nonneg,h,b⟩ := ok i (by simp)
    have e := Int.mul_le_mul_of_nonneg_right h nonneg
    have t := ih (fun j m => ok j (List.mem_cons_of_mem _ m))
    simp only [total,Int.mul_add,Int.add_mul] at e ⊢
    omega

theorem roster (xs : List Entry) (L K D : Int)
    (ok : ∀ i ∈ xs, 0 ≤ i.x ∧ i.f ≤ L+i.p ∧ i.p*i.x ≤ i.a*K+i.u)
    (share : D ≤ total (fun i => i.f*i.x) xs)
    (budget : total Entry.a xs ≤ L) (nonneg : 0 ≤ K) :
    D ≤ L*(K+total Entry.x xs)+total Entry.u xs := by
  have t := priceSum xs L K ok
  have s := Int.mul_le_mul_of_nonneg_right budget nonneg
  rw [Int.mul_add]
  omega

-- A last dispatch is charged from an eligible start. Either K was
-- ineligible or the chosen deadline was no later than K's.
theorem lastGrant {v k V d r q o w : Int}
    (eligible : v ≤ V) (win : k ≤ V → d ≤ k+r)
    (span : w ≤ v+q) (over : w ≤ d+o) :
    w ≤ k+max q (r+o) := by omega

-- J bounds downward changes and E bounds service under-accounting.
theorem serviceCap {x V K c J E : Int}
    (account : x ≤ V+J+E) (last : V ≤ K+c) : x ≤ K+c+J+E := by omega

end EEVDF.Dynamic

namespace EEVDF.Dynamic
-- Register x is the peer minus target tag, frozen at -2g while off
-- the queue. On any interval it increases at least as much as B-K.
inductive Gap (qK qB : Int) : Int → Int → Int → Prop where
  | start (x : Int) : -qK ≤ x → x ≤ qB → Gap qK qB x x 0
  | serveB {x y h t} : Gap qK qB x y h → y ≤ 0 → 0 ≤ t → t ≤ qB →
      Gap qK qB x (y+t) (h+t)
  | serveK {x y h t} : Gap qK qB x y h → 0 ≤ t → -qK ≤ y-t →
      Gap qK qB x (y-t) (h-t)
  | solo {x y h t} : Gap qK qB x y h → 0 ≤ t → Gap qK qB x y (h-t)
  | credit {x y h z} : Gap qK qB x y h → y ≤ z → z ≤ 0 → Gap qK qB x z h

theorem interval {qK qB x y h : Int} (hb : 0 ≤ qB) (g : Gap qK qB x y h) :
    -qK ≤ x ∧ -qK ≤ y ∧ y ≤ qB ∧ h ≤ y-x ∧ h ≤ qK+qB := by
  induction g <;> omega

theorem pairGPS {qK qB x y h D : Int} (hb : 0 ≤ qB)
    (g : Gap qK qB x y h) (busy : 2*D ≤ h) : 2*D ≤ qK+qB := by
  have := interval hb g
  omega

-- The strict example works under independent choices from this box,
-- and both jobs finish before the next wake in the fluid reference.
theorem rectangle {p b : Int} (p1 : 1600000 ≤ p) (p2 : p ≤ 2600000)
    (b1 : 3300000 ≤ b) (b2 : b ≤ 3900000) :
    4000000-p < b ∧ 8000000-p < 2*b ∧ p+2*b < 12000000 ∧
    900000 ≤ b-(4000000-p) ∧ b-(4000000-p) ≤ 2500000 := by omega

end EEVDF.Dynamic
