import Std

/-! Unit quantum. The three coordinates are cumulative service of K, A and B.
Virtual time is (k+a+b)/3. Test eligibility by clearing the denominator.
A strict step supplies an eligible minimum and excludes every competing tie. -/
namespace EEVDF.Three

inductive Client | K | A | B deriving DecidableEq, Repr
open Client

structure State where
  k : Nat
  a : Nat
  b : Nat
deriving DecidableEq, Repr

def clock (s : State) := s.k + s.a + s.b
def serve (s : State) : Client → State
  | K => { s with k := s.k+1 }
  | A => { s with a := s.a+1 }
  | B => { s with b := s.b+1 }

-- r is announced length, u actual length. v is service before this request.
structure Head where
  v : Nat
  r : Nat
  u : Nat

-- m = p + h, so only the B request at v=0 discards service.
def head (p h : Nat) (s : State) : Client → Head
  | K => ⟨s.k,1,1⟩
  | A => if s.a < 2*(p+h)+1 then ⟨0,2*(p+h)+1,2*(p+h)+1⟩ else ⟨s.a,1,1⟩
  | B => if s.b < 2*p+1 then ⟨0,2*(p+h)+2,2*p+1⟩
         else if s.b < 2*p+1+h then ⟨s.b,1,1⟩
         else ⟨2*p+1+h + 2*((s.b-(2*p+1+h))/2),2,2⟩

def service (s : State) : Client → Nat | K => s.k | A => s.a | B => s.b

theorem wellFormed (p h : Nat) (s : State) (i : Client) :
    let g := head p h s i
    g.v ≤ service s i ∧ service s i < g.v+g.u ∧ g.u ≤ g.r ∧
    (g.r ≠ g.u → i = B ∧ g.v = 0 ∧ g.r = g.u+2*h+1) := by
  cases i <;> simp [head, service] <;> (repeat' split) <;> (try simp) <;> omega

theorem recurrence (p h : Nat) (s : State) (i : Client) :
    let g := head p h s i
    let g' := head p h (serve s i) i
    (service s i + 1 < g.v + g.u → g'.v = g.v ∧ g'.r = g.r ∧ g'.u = g.u) ∧
    (service s i + 1 = g.v + g.u → g'.v = g.v + g.u) := by
  cases i <;> simp [head, service, serve] <;> (repeat' split) <;> (try simp) <;> omega

theorem untouched (p h : Nat) (s : State) (i j : Client) (ne : i ≠ j) :
    head p h (serve s i) j = head p h s j := by
  cases i <;> cases j <;> first | rfl | exact absurd rfl ne

def eligible (p h : Nat) (s : State) (i : Client) :=
  3*(head p h s i).v ≤ clock s
def due (p h : Nat) (s : State) (i : Client) :=
  (head p h s i).v + (head p h s i).r

def wins (p h : Nat) (s : State) (i : Client) :=
  eligible p h s i ∧ ∀ j, j ≠ i → eligible p h s j → due p h s i < due p h s j

inductive Forced (p h : Nat) : State → Prop
  | start : Forced p h ⟨0,0,0⟩
  | step {s : State} {i : Client} : Forced p h s → wins p h s i → Forced p h (serve s i)

-- A dispatch proof splits only on the three competitors and on request boundaries.
macro "win" : tactic => `(tactic|
  (constructor
   · simp [eligible,head,clock,serve] <;> (repeat' split) <;> (try simp) <;> omega
   · intro j hj he
     cases j <;> simp [eligible,due,head,clock,serve] at hj he ⊢ <;>
       (repeat' split at *) <;> (try simp_all only) <;> omega))

theorem first (p h n : Nat) (hn : n ≤ p+h) :
    Forced p h ⟨n,2*n,0⟩ := by
  induction n with
  | zero => exact .start
  | succ n ih =>
    have a := Forced.step (i:=K) (ih (by omega)) (by win)
    have b := Forced.step (i:=A) a (by win)
    exact Forced.step (i:=A) b (by win)

theorem middle (p h n : Nat) (hn : n ≤ p) (hh : 4 ≤ h) :
    Forced p h ⟨p+h+1+n,2*(p+h)+1,1+2*n⟩ := by
  induction n with
  | zero =>
    have a := Forced.step (i:=K) (first p h (p+h) (by omega)) (by win)
    have b := Forced.step (i:=A) a (by win)
    exact Forced.step (i:=B) b (by win)
  | succ n ih =>
    have a := Forced.step (i:=K) (ih (by omega)) (by win)
    have b := Forced.step (i:=B) a (by win)
    exact Forced.step (i:=B) b (by win)

def atRun (p h n : Nat) : State := ⟨p+h+1+p,2*(p+h)+1,1+2*p+n⟩

theorem burst (p h n : Nat) (hn : n ≤ h) (hh : 4 ≤ h) :
    Forced p h (atRun p h n) := by
  induction n with
  | zero => exact middle p h p (by omega) hh
  | succ n ih =>
    have a := ih (by omega)
    unfold atRun at *
    exact Forced.step (i:=B) a (by win)

-- A reachable state immediately before the short task is forced to run.
-- The service lag, multiplied by three, is h. Lateness is h-2.
theorem violation (p h : Nat) (hh : 4 ≤ h) :
    let s := atRun p h h
    Forced p h s ∧ wins p h s K ∧ Forced p h (serve s K) ∧
    clock s = 3*s.k + h ∧ clock (serve s K) + 2 = 3*due p h s K + h ∧
    clock s > 3*s.k + 3 ∧ clock (serve s K) > 3*due p h s K + 1 := by
  have a := burst p h h (by omega) hh
  have b : wins p h (atRun p h h) K := by unfold atRun; win
  exact ⟨a,b,.step a b,by simp [atRun,clock]; omega,
    by simp [atRun,clock,serve,due,head]; omega,by simp [atRun,clock]; omega,
    by simp [atRun,clock,serve,due,head]; omega⟩

theorem arbitrarilyBad (c p : Nat) :
    ∃ h s, Forced p h s ∧ wins p h s K ∧
      clock s > 3*s.k + 3*c ∧ clock (serve s K) > 3*due p h s K + c := by
  have a := violation p (3*c+4) (by omega)
  dsimp only at a
  exact ⟨_,_,a.1,a.2.1,by omega,by omega⟩

-- d times the single absolute error is smaller than the announcement.
-- At the same time, both short-client losses exceed an arbitrary c.
theorem smallRelative (c d : Nat) :
    ∃ p h s, 4 ≤ h ∧ d*(2*h+1) < 2*(p+h)+2 ∧
      Forced p h s ∧ wins p h s K ∧ clock s > 3*s.k + 3*c ∧
      clock (serve s K) > 3*due p h s K + c := by
  let h := 3*c+4
  let p := d*(2*h+1)
  have a := violation p h (by unfold h; omega)
  dsimp only at a
  have hh : h = 3*c+4 := rfl
  have hp : p = d*(2*h+1) := rfl
  exact ⟨p,h,atRun p h h,by omega,by omega,a.1,a.2.1,by omega,by omega⟩

end EEVDF.Three
