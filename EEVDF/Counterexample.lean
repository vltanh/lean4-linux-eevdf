module

public import EEVDF.Defs

@[expose] public section

/-! Unit quantum. The three coordinates are cumulative service of K, A and B.
Virtual time is (k+a+b)/3. Test eligibility by clearing the denominator.
A strict step supplies an eligible minimum and excludes every competing tie. -/

namespace EEVDF.Three

open Client

theorem wellFormed (p h : Nat) (s : State) (i : Client) :
    let g := head p h s i
    g.v ≤ service s i ∧ service s i < g.v + g.u ∧ g.u ≤ g.r ∧
    (g.r ≠ g.u → i = B ∧ g.v = 0 ∧ g.r = g.u + 2 * h + 1) := by
  cases i <;> simp [head, service] <;> (repeat' (first | split | simp)) <;> omega

theorem recurrence (p h : Nat) (s : State) (i : Client) :
    let g := head p h s i
    let g' := head p h (serve s i) i
    (service s i + 1 < g.v + g.u → g'.v = g.v ∧ g'.r = g.r ∧ g'.u = g.u) ∧
    (service s i + 1 = g.v + g.u → g'.v = g.v + g.u) := by
  cases i <;> simp [head, service, serve] <;> grind

theorem untouched (p h : Nat) (s : State) (i j : Client) (ne : i ≠ j) :
    head p h (serve s i) j = head p h s j := by
  cases i <;> cases j <;> first | rfl | exact absurd rfl ne

-- A dispatch proof splits only on the three competitors and on request boundaries.
local macro "win" : tactic => `(tactic|
  (constructor
   · simp [eligible, head, clock, serve] <;> grind
   · intro j hj he
     cases j <;> simp (disch := omega) [eligible, due, head, clock, serve] at hj he ⊢ <;>
       grind))

theorem first (p h n : Nat) (hn : n ≤ p + h) :
    Forced p h ⟨n, 2 * n, 0⟩ := by
  induction n with
  | zero => exact .start
  | succ n ih =>
    have a := Forced.step (i := K) (ih (by omega)) (by win)
    have b := Forced.step (i := A) a (by win)
    exact Forced.step (i := A) b (by win)

theorem middle (p h n : Nat) (hn : n ≤ p) (hh : 4 ≤ h) :
    Forced p h ⟨p + h + 1 + n, 2 * (p + h) + 1, 1 + 2 * n⟩ := by
  induction n with
  | zero =>
    have a := Forced.step (i := K) (first p h (p + h) (by omega)) (by win)
    have b := Forced.step (i := A) a (by win)
    exact Forced.step (i := B) b (by win)
  | succ n ih =>
    have a := Forced.step (i := K) (ih (by omega)) (by win)
    have b := Forced.step (i := B) a (by win)
    exact Forced.step (i := B) b (by win)

def atRun (p h n : Nat) : State := ⟨p + h + 1 + p, 2 * (p + h) + 1, 1 + 2 * p + n⟩

theorem burst (p h n : Nat) (hn : n ≤ h) (hh : 4 ≤ h) :
    Forced p h (atRun p h n) := by
  induction n with
  | zero => exact middle p h p (by omega) hh
  | succ n ih =>
    have a := ih (by omega)
    unfold atRun at *
    exact Forced.step (i := B) a (by win)

/-- At time 20 the peer with tag 14 wins. Its renewal crosses below the
target's tag 8, and it keeps winning through time 26. -/
theorem deadlineCrossing (n : Nat) (hn : n ≤ 6) :
    let s : State := ⟨7, 13, n⟩
    Forced 0 6 s ∧ wins 0 6 s B ∧ clock s = 20 + n ∧
    due 0 6 s K = 8 ∧ due 0 6 s B = (if n = 0 then 14 else n + 1) := by
  have run : Forced 0 6 ⟨7, 13, n⟩ := by
    cases n with
    | zero =>
      have a := Forced.step (i := K) (first 0 6 6 (by decide)) (by win)
      exact Forced.step (i := A) a (by win)
    | succ n => simpa [atRun, Nat.add_comm] using burst 0 6 n (by omega) (by decide)
  refine ⟨run, ?_, rfl, rfl, ?_⟩
  · win
  · simp [due, head]
    grind

-- A reachable state immediately before the short task is forced to run.
-- The service lag, multiplied by three, is h. Lateness is h-2.
theorem violation (p h : Nat) (hh : 4 ≤ h) :
    let s := atRun p h h
    Forced p h s ∧ wins p h s K ∧ Forced p h (serve s K) ∧
    clock s = 3 * s.k + h ∧ clock (serve s K) + 2 = 3 * due p h s K + h ∧
    clock s > 3 * s.k + 3 ∧ clock (serve s K) > 3 * due p h s K + 1 := by
  have a := burst p h h (by omega) hh
  have b : wins p h (atRun p h h) K := by unfold atRun; win
  exact ⟨a, b, .step a b, by simp [atRun, clock]; omega,
    by simp [atRun, clock, serve, due, head]; omega, by simp [atRun, clock]; omega,
    by simp [atRun, clock, serve, due, head]; omega⟩

theorem arbitrarilyBad (c p : Nat) :
    ∃ h s, Forced p h s ∧ wins p h s K ∧
      clock s > 3 * s.k + 3 * c ∧ clock (serve s K) > 3 * due p h s K + c := by
  have a := violation p (3 * c + 4) (by omega)
  dsimp only at a
  exact ⟨_, _, a.1, a.2.1, by omega, by omega⟩

-- d times the single absolute error is smaller than the announcement.
-- At the same time, both short-client losses exceed an arbitrary c.
theorem smallRelative (c d : Nat) :
    ∃ p h s, 4 ≤ h ∧ d * (2 * h + 1) < 2 * (p + h) + 2 ∧
      Forced p h s ∧ wins p h s K ∧ clock s > 3 * s.k + 3 * c ∧
      clock (serve s K) > 3 * due p h s K + c := by
  let h := 3 * c + 4
  let p := d * (2 * h + 1)
  have a := violation p h (by unfold h; omega)
  dsimp only at a
  have hh : h = 3 * c + 4 := rfl
  have hp : p = d * (2 * h + 1) := rfl
  exact ⟨p, h, atRun p h h, by omega, by omega, a.1, a.2.1, by omega, by omega⟩

end EEVDF.Three
