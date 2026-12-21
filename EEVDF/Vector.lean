module

public import EEVDF.Bound

@[expose] public section

/-! Auxiliary lemmas for comparing the budget at two cutoffs.
Only fixed populations with virtual arrival zero are considered. -/

namespace EEVDF.Bound

def spill (D : Int) (y : Row) := if y.d ≤ D then 0 else y.w * (y.v - D)

theorem spillShift {D T : Int} (ord : D ≤ T) (y : Row) :
    spill D y ≤ spill T y + y.w * (T - D) := by
  have a := Int.mul_nonneg (Int.le_of_lt y.pos) (show 0 ≤ T - D by omega)
  have b := y.vd
  have c := Int.mul_le_mul_of_nonneg_left b (Int.le_of_lt y.pos)
  unfold spill
  simp only [Int.mul_sub] at *
  split <;> split <;> try omega
  have := Int.mul_le_mul_of_nonneg_left (show y.d ≤ T by omega) (Int.le_of_lt y.pos)
  omega

theorem compareCutoffs {D T : Int} (ord : D ≤ T) (ys : List Row) :
    total (spill D) ys ≤ total (spill T) ys + weight ys * (T - D) := by
  induction ys with
  | nil => simp [total, weight]
  | cons y ys ih =>
    change spill D y + total (spill D) ys ≤
        spill T y + total (spill T) ys + (y.w + weight ys) * (T - D)
    rw [Int.add_mul]
    have := spillShift ord y
    omega

theorem accounting {D V : Int} {xs : List Row}
    (nonneg : 0 ≤ D) (arr : ∀ x ∈ xs, x.a = 0) :
    phi D V xs = total (lag V) xs + total (spill D) xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    have a := arr y (by simp)
    have eq := ih (fun x hx => arr x (List.mem_cons_of_mem y hx))
    change term D V y + phi D V ys = lag V y + total (lag V) ys +
      (spill D y + total (spill D) ys)
    rw [eq]
    unfold term lag spill cutoff
    rw [show max D y.a = D by omega]
    split <;> simp only [Int.mul_sub] at * <;> omega

-- With weight g on the exceptional peer and a on the other peers,
-- eliminate x, the gap between its old tag and the chosen cutoff.
theorem blend {g a P q E B x : Int} (gp : 0 < g) (ap : 0 ≤ a)
    (old : P < q + B + a * x) (new : P < q + E - g * x) :
    (a + g) * (P - q) < a * E + g * B := by
  have b := Int.mul_lt_mul_of_pos_left old gp
  have e := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt new) ap
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub] at b e ⊢
  rw [← Int.mul_assoc g a, Int.mul_comm g a, Int.mul_assoc a g] at b
  omega

end EEVDF.Bound
