import Std

/-! Arithmetic projection of the 6.18.64 equal-charge path.
One nice-zero task K, 32 nice +19 peers. Units are nanoseconds.
h counts K turns, p counts *complete* peer rounds and a is the
number already served in this round. Equal deadline ties can go
either way. No claims about C semantics or other kernel states. -/
namespace EEVDF.Linux

def Q : Nat := 4000000
def R : Nat := 2800000
def charge (n : Nat) := n * 286331153 / 4194304
def D : Nat := 273066666
def S : Nat := 191146666

theorem reciprocal : charge Q = D ∧ charge R = S ∧ 15*D ≤ 1024*Q := by decide

def kTag (half : Bool) (h : Nat) := h*Q + if half && h == 0 then R/2 else R
def peerTag (half : Bool) (p : Nat) := p*D + if half && p == 0 then S/2 else S
def total (h p a : Nat) := 1024*(h*Q) + 15*(32*(p*D)+a*D)
def kReady (h p a : Nat) := 1504*(h*Q) ≤ total h p a
def pReady (h p a : Nat) := 1504*(p*D) ≤ total h p a

def winK (b : Bool) (h p a : Nat) :=
  kReady h p a ∧ (pReady h p a → kTag b h ≤ peerTag b p)
def winP (b : Bool) (h p a : Nat) :=
  pReady h p a ∧ (kReady h p a → peerTag b p ≤ kTag b h)

-- No peer with p+1 turns can overtake a remaining peer with p turns.
theorem noSkip (b : Bool) (h p a : Nat)
    (hready : 1504*((p+1)*D) ≤ total h p a) :
    pReady h p a ∧ peerTag b p < peerTag b (p+1) := by
  unfold pReady peerTag
  simp only [D,S] at *
  split <;> split <;> omega

theorem choice (b : Bool) (h p a : Nat) : winK b h p a ∨ winP b h p a := by
  unfold winK winP kReady pReady total
  simp only [D,Q]
  omega

inductive Prefix (b : Bool) : Nat → Nat → Nat → Prop
  | start : Prefix b 0 0 0
  | heavy {h p a} : Prefix b h p a → a < 32 → winK b h p a → Prefix b (h+1) p a
  | peer {h p a} : Prefix b h p a → a < 32 → winP b h p a → Prefix b h p (a+1)
  | reset {h p} : Prefix b h p 32 → Prefix b h (p+1) 0

theorem cap {b : Bool} {h p a : Nat} (run : Prefix b h p a) :
    h*Q+R ≤ p*D+S+Q ∧ a ≤ 32 := by
  induction run with
  | start => decide
  | heavy _ small pick ih =>
    unfold winK kReady pReady total kTag peerTag at pick
    simp only [D,S,Q,R] at *
    split at pick <;> split at pick <;> simp only [Bool.and_eq_true,beq_iff_eq] at * <;> omega
  | peer _ _ ih => omega
  | reset _ ih => simp only [D,S,Q,R] at *; omega

-- Any legal choice strictly reduces the remaining upper bound on
-- the number of turns until the round is full.
theorem extendAux {b : Bool} {p : Nat} (fuel : Nat) :
    ∀ h a, Prefix b h p a → h+a+fuel = p*D+S+Q+32 →
      ∃ k, h ≤ k ∧ Prefix b k p 32 := by
  induction fuel with
  | zero =>
    intro h a run eq
    have c := cap run
    simp only [D,S,Q,R] at *
    omega
  | succ n ih =>
    intro h a run eq
    have c := cap run
    by_cases endRound : a=32
    · subst a; exact ⟨h,by omega,run⟩
    have small : a<32 := by omega
    rcases choice b h p a with pick|pick
    · obtain ⟨k,le,done⟩ := ih (h+1) a (.heavy run small pick) (by omega)
      exact ⟨k,by omega,done⟩
    · exact ih h (a+1) (.peer run small pick) (by omega)

theorem complete {b : Bool} {h p a : Nat} (run : Prefix b h p a) :
    ∃ k, h ≤ k ∧ Prefix b k p 32 := by
  have c := cap run
  apply extendAux (p*D+S+Q+32-(h+a)) h a run
  simp only [D,S,Q,R] at *
  omega

theorem reachable (b : Bool) (p : Nat) : ∃ h, Prefix b h p 32 := by
  induction p with
  | zero =>
    obtain ⟨k,_,done⟩ := complete (Prefix.start (b:=b))
    exact ⟨k,done⟩
  | succ p ih =>
    obtain ⟨h,r⟩ := ih
    obtain ⟨k,_,done⟩ := complete (.reset r)
    exact ⟨k,done⟩

theorem lastPeer {b : Bool} {h p : Nat} (run : Prefix b h p 32) :
    winP b h p 31 := by
  cases run with
  | heavy _ small _ => omega
  | peer _ _ pick => exact pick

-- At the update, before a new pick, zero_vruntime equals the floored
-- weighted mean. The key is negative and its magnitude is given here.
def zeroAt (h p : Nat) := total h p 32 / 1504

theorem everyRound {b : Bool} {h p : Nat} (run : Prefix b h p 32) :
    h*Q + 25761702 ≤ zeroAt h p ∧
    1504*(h*Q + 25761702) ≤ 1024*((h+32*(p+1))*Q) := by
  have c := cap run
  simp only [zeroAt,total,D,S,Q,R] at *
  omega

theorem afterStartup {b : Bool} {h p : Nat} (run : Prefix b h p 32) (pos : 1 ≤ p) :
    zeroAt h p ≤ h*Q + 27038297 := by
  have pick := lastPeer run
  unfold winP kReady pReady total kTag peerTag at pick
  simp only [zeroAt,total,D,S,Q,R,Bool.and_eq_true,beq_iff_eq] at *
  split at pick <;> split at pick <;> omega

theorem secondRound {b : Bool} {h : Nat} (run : Prefix b h 1 32) :
    h = 116 ∧ h+64=180 ∧ zeroAt h 1 = 490212765 ∧
    zeroAt h 1 - h*Q = 26212765 ∧ 2*(R+Q) < zeroAt h 1 - h*Q := by
  have low := everyRound run
  have high := afterStartup run (by decide)
  simp only [zeroAt,total,D,S,Q,R] at *
  have fixed : h=116 := by omega
  subst h
  decide

-- The last selection pins K to a closed interval one tick wide.
theorem beforeLast {b : Bool} {h p : Nat} (run : Prefix b h p 32) (pos : 1 ≤ p) :
    p*D+S ≤ h*Q+R ∧ h*Q+R ≤ p*D+S+Q := by
  have c := (cap run).1
  refine ⟨?_, c⟩
  have w := lastPeer run
  unfold winP pReady kReady total kTag peerTag at w
  simp only [D,S,Q,R,Bool.and_eq_true,beq_iff_eq] at *
  split at w <;> split at w <;> omega

-- For a nonzero phase 2j there is no deadline tie at this boundary.
theorem phaseLag {b : Bool} {h p j : Nat} (run : Prefix b h p 32)
    (pos : 1 ≤ p) (small : 1 ≤ j) (large : j < 2000000)
    (phase : (p*D+S-R)%Q = 2*j) :
    zeroAt h p - h*Q = (480*(80720000+2*j))/1504 := by
  have pair := beforeLast run pos
  have idx : h = (p*D+S-R)/Q+1 := by
    simp only [Q,D,S,R] at *
    omega
  have gap : h*Q + 80720000 + 2*j = p*D + D := by
    simp only [Q,D,S,R] at *
    omega
  clear idx phase pair
  simp only [zeroAt,total,Q,D] at *
  omega

-- Use the inverse of D/2 modulo 2,000,000. Every phase occurs
-- in every block of this length, including blocks far from startup.
theorem phaseBlock (start j : Nat) (small : j < 2000000) :
    ∃ p, start ≤ p ∧ p < start+2000000 ∧ (p*D+S-R)%Q = 2*j := by
  let x := 919999 + 1199997*j
  let y := x%2000000 + (start/2000000)*2000000
  have a : (y*D+S-R)%Q = 2*j := by
    dsimp [y,x,D,S,R,Q]
    omega
  by_cases hy : start ≤ y
  · refine ⟨y,hy,?_,a⟩
    unfold y
    omega
  · refine ⟨y+2000000,?_,?_,?_⟩
    · unfold y
      omega
    · omega
    · simp only [D,S,R,Q] at *
      omega

theorem spectrum (b : Bool) (start L : Nat) (pos : 1 ≤ start)
    (lo : 25761702 ≤ L) (hi : L ≤ 27038297) :
    ∃ p, start ≤ p ∧ p < start+2000000 ∧
      (∃ h, Prefix b h p 32) ∧
      ∀ h, Prefix b h p 32 → zeroAt h p - h*Q = L := by
  let j := max 1 ((L*1504+959-480*80720000)/960)
  have jlo : 1 ≤ j := by unfold j; omega
  have jhi : j < 2000000 := by unfold j; omega
  have hit : (480*(80720000+2*j))/1504 = L := by unfold j; omega
  obtain ⟨p,left,right,phase⟩ := phaseBlock start j jhi
  refine ⟨p,left,right,reachable b p,?_⟩
  intro h run
  exact (phaseLag run (by omega) jlo jhi phase).trans hit

-- The live interval calculation is relative to the participating
-- workers’ service. The l values are scaled by 1744. Any constant initial credit cancels.
theorem interval (l₀ l₁ : Int) (eq : l₁-l₀ ≥ 1024*67998707) :
    l₁-l₀ > 1744*39925846 ∧ (l₀ < -(1744*13600000) ∨ 1744*13600000 < l₁) := by omega

/-! Timing variation. The first charge and the tail of one turn together
take 3.8 to 4.1 ms. A tail of at most 30 microseconds is still unpaid
at the tick. The initial virtual coordinates may span one millisecond. -/
namespace Variable

theorem oneTurn {x y start : Nat} (hi : x+y ≤ 4100000) (phase : start ≤ 1000000) :
    start + charge x + charge y ≤ 280893333 := by
  unfold charge
  omega

theorem twoTicks {x y z : Nat} (lo : 3800000 ≤ x+y) (next : 3770000 ≤ z) :
    516778664 ≤ charge x + charge y + charge z := by
  unfold charge
  omega

-- A not-yet-complete peer supplies the comparison. If ineligible,
-- its v exceeds the mean, which exceeds or equals the winner's v.
theorem heavyBound {v tag peer chargeK : Nat} (limit : peer ≤ 280893333)
    (selected : v ≤ peer ∨ tag ≤ peer+S)
    (ordinary : v ≤ 1000000 ∨ v+R ≤ tag+30000)
    (cap : chargeK ≤ 4100000) : v+chargeK ≤ 473369999 := by
  simp only [S,R] at *
  omega

theorem cannotRepeat {v peer : Nat} (small : peer ≤ 280893333)
    (done : 516778664 ≤ v) (picked : v ≤ peer ∨ v ≤ peer+S) : False := by
  unfold S at picked
  omega

theorem lagFloor {v : Nat} (xs : List Nat)
    (k : v ≤ 473369999) (many : xs.length = 32)
    (peers : ∀ x ∈ xs, 516778664 ≤ x) :
    v+13853829 ≤ (1024*v+15*xs.sum)/1504 := by
  have aux : ∀ ys : List Nat, (∀ x ∈ ys, 516778664 ≤ x) →
      ys.length * 516778664 ≤ ys.sum := by
    intro ys
    induction ys with
    | nil => simp
    | cons x ys ih =>
      intro all
      have a := all x (by simp)
      have b := ih (fun y hy => all y (List.mem_cons_of_mem x hy))
      simp only [List.sum_cons,List.length_cons]
      omega
  have := aux xs peers
  omega

end Variable
end EEVDF.Linux
