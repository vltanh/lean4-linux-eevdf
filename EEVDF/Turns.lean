module

public import Std

@[expose] public section

/-! First round of the separate constant-turn model. With one weight-m
task, m unit peers, slice R=1 and charge Q=2, the state (h,a) counts
heavy and fresh peer turns. Each fresh peer has tag 1 and is eligible.
An already served peer has tag 3, so cannot win while a < m. The heavy
task is eligible iff h ≤ a, and has tag (2*h+1)/m. -/

namespace EEVDF.Turns

inductive Round (m : Nat) : Nat → Nat → Prop
  | zero : Round m 0 0
  | heavy {h a} : Round m h a → a < m → h ≤ a → 2 * h + 1 < m → Round m (h + 1) a
  | peer {h a} : Round m h a → a < m → (a < h ∨ m < 2 * h + 1) → Round m h (a + 1)

theorem alternate (n i : Nat) (le : i ≤ n) : Round (2 * n) i i := by
  induction i with
  | zero => exact .zero
  | succ i ih =>
    exact .peer (.heavy (ih (by omega)) (by omega) (by omega) (by omega)) (by omega) (by omega)

theorem finish (n i : Nat) (le : i ≤ n) : Round (2 * n) n (n + i) := by
  induction i with
  | zero => exact alternate n n (by omega)
  | succ i ih => exact Round.peer (h := n) (a := n + i) (ih (by omega)) (by omega) (by omega)

-- Elapsed time is twice total turns, heavy entitlement is half that.
theorem linear (n : Nat) (pos : 0 < n) :
    0 < 2 * n ∧ Round (2 * n) n (2 * n) ∧ (n + 2 * n) - 2 * n = n := by
  have a := finish n n (by omega)
  rw [show n + n = 2 * n by omega] at a
  exact ⟨by omega, a, by omega⟩

end EEVDF.Turns
