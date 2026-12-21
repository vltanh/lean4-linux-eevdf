module

public import Std

@[expose] public section

/-! A deadline cutoff certificate for any finite number of clients. All
coordinates are integers after common scaling. The rule is deliberately
permissive: no history of a client below the cutoff is needed. The only
deadline assumption on a trace is that at every decision either V < D or
a pending head has deadline at most D. In the application, take the largest tag of the
tracked client through the observation; before its entry the clock is < D.
-/

namespace EEVDF.Bound

structure Row where
  w : Int
  a : Int  -- virtual arrival
  e : Int  -- eligibility of the current request
  v : Int  -- a + actual service / w
  d : Int  -- nominal virtual deadline
  pos : 0 < w
  ae : a ≤ e
  ev : e ≤ v
  vd : v ≤ d

def lag (V : Int) (r : Row) := r.w * (V - r.v)

def cutoff (D : Int) (r : Row) := if r.d ≤ D then r.v else max D r.a

def term (D V : Int) (r : Row) := r.w * (V - cutoff D r)

def total (f : Row → Int) : List Row → Int
  | [] => 0
  | r :: rs => f r + total f rs

def weight := total Row.w

def pool (D : Int) := total (fun r => if r.a ≤ D then r.w else 0)

def phi (D V : Int) := total (term D V)

theorem rearrange (f : Row → Int) {xs ys : List Row} (h : xs.Perm ys) :
    total f xs = total f ys := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [total, ih]
  | swap => simp [total]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem shift (xs : List Row) (D V U : Int) :
    phi D U xs = phi D V xs + weight xs * (U - V) := by
  induction xs with
  | nil => simp [phi, weight, total]
  | cons r xs ih =>
    change term D U r + phi D U xs =
        term D V r + phi D V xs + (r.w + weight xs) * (U - V)
    rw [ih, Int.add_mul]
    simp only [term, Int.mul_sub]
    omega

def beats (V : Int) (r : Row) (xs : List Row) :=
  ∀ x ∈ xs, x.e ≤ V → r.d ≤ x.d

theorem othersNonpos {r : Row} {xs : List Row} {D V : Int}
    (late : D < r.d) (h : beats V r xs) (lo : V < D) : phi D V xs ≤ 0 := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons x xs ih =>
    have t := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    have gt : V ≤ cutoff D x := by
      unfold cutoff
      split
      · have p := h x (by simp)
        have := x.ev
        omega
      · omega
    have g := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt x.pos) (Int.sub_nonpos_of_le gt)
    change x.w * (V - cutoff D x) + phi D V xs ≤ 0
    omega

-- No post-cutoff pick can occur after the clock reaches D if some
-- pending request is due by D. Membership need not use a fixed index.
theorem guardOfPending {V D : Int} {r : Row} {xs : List Row}
    (best : beats V r xs) (pend : ∃ x ∈ r :: xs, x.d ≤ D) :
    r.d ≤ D ∨ V < D := by
  obtain ⟨x, hx, le⟩ := pend
  rcases List.mem_cons.mp hx with h | h
  · subst x; exact .inl le
  · have a := best x h
    have := x.ev
    have := x.vd
    omega

-- The left disjunct handles continuation of an unfinished request.
-- If a later deadline drops below D the old request must have completed.
structure Move (D q E V U : Int) (x y : Row) (xs : List Row) : Prop where
  selected : beats V x xs
  eligible : x.e ≤ V
  guard : x.d ≤ D ∨ V < D
  same : y.w = x.w
  charged : (x.w + weight xs) * (U - V) = x.w * (y.v - x.v)
  cap : x.d ≤ D ∨ x.w * (y.v - x.v) ≤ q
  within : y.v ≤ x.d
  reset : x.d ≤ D ∨ y.d = x.d ∨ x.w * (x.d - x.v) ≤ q + E

-- Bridge from a cap on the final turn and an unused-service cap to
-- the residual bound. Alternatively use the announced length directly.
theorem residual {x y : Row} {q E : Int}
    (cap : x.w * (y.v - x.v) ≤ q) (unused : x.w * (x.d - y.v) ≤ E) :
    x.w * (x.d - x.v) ≤ q + E := by
  simp only [Int.mul_sub] at *
  omega

theorem step {D q E V U : Int} {x y : Row} {xs : List Row}
    (h : Move D q E V U x y xs) (ep : 0 ≤ E)
    (prior : phi D V (x :: xs) < q + E) : phi D U (y :: xs) < q + E := by
  change term D U y + phi D U xs < _
  change term D V x + phi D V xs < _ at prior
  rw [shift xs D V U]
  have charge := h.charged
  rw [Int.add_mul, Int.mul_sub x.w] at charge
  unfold term at *
  rw [h.same]
  by_cases z : x.d ≤ D
  · have b : y.v ≤ cutoff D y := by
      unfold cutoff; have := h.within
      split <;> omega
    have m := Int.mul_le_mul_of_nonneg_left b (Int.le_of_lt x.pos)
    simp only [cutoff, ite_eq_left z, Int.mul_sub] at prior
    rw [Int.mul_sub]
    simp only [Int.mul_sub] at charge ⊢
    omega
  · have lo := h.guard.resolve_left z
    have no := othersNonpos (Int.lt_of_not_ge z) h.selected lo
    have small := Int.mul_lt_mul_of_pos_left lo x.pos
    have cap := h.cap.resolve_left z
    simp only [Int.mul_sub] at charge cap ⊢
    by_cases z' : y.d ≤ D
    · have b := h.reset.resolve_left z
      have a := b.resolve_left (by omega)
      have cmp := Int.mul_lt_mul_of_pos_left (Int.lt_of_not_ge z) x.pos
      rw [Int.mul_sub] at a
      simp only [cutoff, ite_eq_left z']
      omega
    · have b : D ≤ cutoff D y := by unfold cutoff; split <;> omega
      have m := Int.mul_le_mul_of_nonneg_left b (Int.le_of_lt x.pos)
      omega

-- Service followed immediately by departure combines the virtual-clock
-- advance with the redistribution of remaining lag in equation (14).
theorem leave {D q E V U : Int} {x : Row} {xs : List Row}
    (best : beats V x xs) (guard : x.d ≤ D ∨ V < D)
    (finalCap : x.w * (x.d - x.v) ≤ q + E)
    (jump : weight xs * (U - V) = lag V x)
    (prior : phi D V (x :: xs) < q + E) : phi D U xs < q + E := by
  rw [shift xs D V U, jump]
  change term D V x + phi D V xs < _ at prior
  by_cases le : x.d ≤ D
  · simp only [term, cutoff, ite_eq_left le] at prior
    unfold lag
    omega
  · have lo := guard.resolve_left le
    have no := othersNonpos (Int.lt_of_not_ge le) best lo
    have a := Int.mul_lt_mul_of_pos_left (show V < x.d by omega) x.pos
    simp only [lag, Int.mul_sub] at finalCap ⊢
    omega

inductive History (D q E : Int) : Int → List Row → Prop
  | empty (V) : History D q E V []
  | perm {V xs ys} : History D q E V xs → xs.Perm ys → History D q E V ys
  | join {V xs} (x : Row) : History D q E V xs → x.a = V → x.v = V →
      History D q E V (x :: xs)
  | dispatch {V U xs x y} : History D q E V (x :: xs) → Move D q E V U x y xs →
      History D q E U (y :: xs)
  | departure {V U xs x} : History D q E V (x :: xs) → beats V x xs →
      (x.d ≤ D ∨ V < D) → x.w * (x.d - x.v) ≤ q + E →
      weight xs * (U - V) = lag V x → History D q E U xs

theorem invariant {D q E V : Int} {xs : List Row} (qp : 0 < q) (ep : 0 ≤ E)
    (h : History D q E V xs) : phi D V xs < q + E := by
  induction h with
  | empty => simp [phi, total]; omega
  | perm _ p ih => unfold phi; rw [← rearrange _ p]; exact ih
  | @join V xs x _ arr v ih =>
    have le : V ≤ cutoff D x := by unfold cutoff; split <;> omega
    have a := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt x.pos) (Int.sub_nonpos_of_le le)
    change x.w * (V - cutoff D x) + phi D V xs < _
    omega
  | dispatch _ mv ih => exact step mv ep ih
  | departure _ best g cap jump ih => exact leave best g cap jump ih

theorem lower {D V : Int} (xs : List Row)
    (active : ∀ r ∈ xs, r.a ≤ V) : pool D xs * (V - D) ≤ phi D V xs := by
  induction xs with
  | nil => simp [pool, phi, total]
  | cons x xs ih =>
    have h := ih (fun y hy => active y (List.mem_cons_of_mem x hy))
    have live := active x (by simp)
    change ((if x.a ≤ D then x.w else 0) + pool D xs) * (V - D) ≤ term D V x + phi D V xs
    rw [Int.add_mul]
    unfold term
    have vd := x.vd
    by_cases b : x.a ≤ D
    · have le : cutoff D x ≤ D := by unfold cutoff; split <;> omega
      have a := Int.mul_le_mul_of_nonneg_left (show V - D ≤ V - cutoff D x by omega) (Int.le_of_lt x.pos)
      rw [ite_eq_left b]
      omega
    · have le : cutoff D x ≤ V := by unfold cutoff; split <;> omega
      have a := Int.mul_nonneg (Int.le_of_lt x.pos) (show 0 ≤ V - cutoff D x by omega)
      rw [ite_eq_right b, Int.zero_mul]
      omega

theorem budget {D q E V : Int} {x : Row} {xs : List Row}
    (qp : 0 < q) (ep : 0 ≤ E) (h : History D q E V (x :: xs))
    (active : ∀ r ∈ xs, r.a ≤ V) (due : x.d ≤ D) :
    x.w * (D - x.v) + (x.w + pool D xs) * (V - D) < q + E := by
  have inv := invariant qp ep h
  have b := lower (D := D) xs active
  change term D V x + phi D V xs < _ at inv
  simp only [term, cutoff, ite_eq_left due, Int.mul_sub] at inv
  rw [Int.add_mul, Int.mul_sub, Int.mul_sub x.w]
  omega

theorem poolNonneg (D : Int) (xs : List Row) : 0 ≤ pool D xs := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons x xs ih =>
    change 0 ≤ (if x.a ≤ D then x.w else 0) + pool D xs
    have := x.pos
    split <;> omega

-- The full affine estimate. Taking q=H and E=0 permits an independent
-- residual budget H on crossing turns, even if the tracked job is larger.
theorem weighted {D q E V U : Int} {x : Row} {xs : List Row}
    (qp : 0 < q) (ep : 0 ≤ E) (h : History D q E V (x :: xs))
    (active : ∀ r ∈ xs, r.a ≤ V) (due : x.d ≤ D) (small : x.w * (D - x.v) ≤ U) :
    (x.w + pool D xs) * lag V x < pool D xs * U + x.w * (q + E) := by
  have a := Int.mul_lt_mul_of_pos_left (budget qp ep h active due) x.pos
  have b := Int.mul_le_mul_of_nonneg_left small (poolNonneg D xs)
  have eq : lag V x = x.w * (D - x.v) + x.w * (V - D) := by
    unfold lag
    simp only [Int.mul_sub]
    omega
  rw [eq, Int.mul_add, Int.add_mul (x.w) (pool D xs) (x.w * (D - x.v)),
      ← Int.mul_assoc (x.w + pool D xs) x.w, Int.mul_comm (x.w + pool D xs) x.w,
      Int.mul_assoc x.w (x.w + pool D xs)]
  rw [Int.mul_add] at a
  omega

-- W_eff * lag < W_eff * q + w * E, with no division or rounding.
theorem short {D q E V : Int} {x : Row} {xs : List Row}
    (qp : 0 < q) (ep : 0 ≤ E) (h : History D q E V (x :: xs))
    (active : ∀ r ∈ xs, r.a ≤ V) (due : x.d ≤ D) (small : x.w * (D - x.v) ≤ q) :
    (x.w + pool D xs) * lag V x < (x.w + pool D xs) * q + x.w * E := by
  have a := weighted qp ep h active due small
  rw [Int.mul_add] at a
  rw [Int.add_mul x.w (pool D xs) q]
  omega

end EEVDF.Bound
