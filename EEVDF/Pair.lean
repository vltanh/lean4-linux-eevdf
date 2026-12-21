module

public import Std

@[expose] public section

/-! Two clients of weight one. The first asks for and consumes n, the
second asks for n+1 and consumes either n+1 or one. Both continue with
units. Lag below is multiplied by two, and lead is its negative. -/

namespace EEVDF.Pair

def tags (r u s : Nat) : Nat × Nat :=
  if s < u then (0, r) else (s, s + 1)

def best (t : Nat) (x y : Nat × Nat) :=
  2 * x.1 ≤ t ∧ (2 * y.1 ≤ t → x.2 < y.2)

inductive Run (n u : Nat) : Nat → Nat → Prop
  | zero : Run n u 0 0
  | left {a b} : Run n u a b →
      best (a + b) (tags n n a) (tags (n + 1) u b) → Run n u (a + 1) b
  | right {a b} : Run n u a b →
      best (a + b) (tags (n + 1) u b) (tags n n a) → Run n u a (b + 1)

theorem initialRun (n u i : Nat) (pos : 0 < u) (le : i ≤ n) : Run n u i 0 := by
  induction i with
  | zero => exact .zero
  | succ i ih =>
    apply Run.left (ih (by omega))
    simp [best, tags, show i < n by omega, pos]

-- New unit request not yet eligible, all estimates exact, 2*lead = n.
theorem ahead (n : Nat) (hn : 3 ≤ n) :
    Run n (n + 1) n 0 ∧ tags n n n = (n, n + 1) ∧
    2 * (tags n n n).1 > n ∧ n + 2 < 2 * n := by
  refine ⟨initialRun _ _ _ (by omega) (by omega), ?_, ?_, by omega⟩ <;> simp [tags] <;> omega

-- New unit request already overdue, 2*lag = n-1.
theorem behind (n : Nat) (hn : 4 ≤ n) :
    Run n 1 n 1 ∧ tags (n + 1) 1 1 = (1, 2) ∧ 2 * 2 < n + 1 ∧ 2 * 1 + 2 < n + 1 := by
  refine ⟨.right (initialRun _ _ _ (by omega) (by omega)) ?_, by simp [tags], by omega, by omega⟩
  simp [best, tags]
  omega

end EEVDF.Pair
