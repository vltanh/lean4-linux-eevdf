module

public import Std

@[expose] public section

/-! Weighted GPS upper certificate. Time is scaled to common integer units.
a = target weight, W = total weight, D = target GPS shortfall.
z_i = max_t (a * (actual_i - GPS_i) + w_i * D(t)).
The real-time busy-period reduction and sharp examples are in the paper. -/

namespace EEVDF.Fluid

structure Peer where
  w : Int
  c : Int
  z : Int

def sum (g : Peer → Int) : List Peer → Int
  | [] => 0
  | i :: is => g i + sum g is

def cost (W : Int) (i : Peer) := (W - i.w) * i.c

def Peak (a W Z : Int) (i : Peer) : Prop :=
  0 ≤ i.w ∧ i.w ≤ W ∧ 0 ≤ i.c ∧ ∃ d : Int,
    (i.z ≤ i.w * d ∧ W * d ≤ Z) ∨
    (i.z ≤ a * i.c + i.w * d ∧ (W - i.w) * d ≤ Z - i.z)

-- The two increments are measured since the peer last had zero lead.
theorem crossing {a w x y g h c d d' z : Int}
    (localCap : a * x ≤ w * y + a * c) (gps : w * h ≤ a * g)
    (balance : d' = d + h - y)
    (peak : z = a * (x - g) + w * d') : z ≤ a * c + w * d := by
  rw [balance, Int.mul_sub, Int.mul_sub, Int.mul_add] at peak
  omega

theorem one {a W Z : Int} {i : Peer} (pos : 0 < a) (p : Peak a W Z i) :
    W * i.z ≤ a * cost W i + i.w * Z := by
  obtain ⟨hw, ub, hc, d, h⟩ := p
  have nW : 0 ≤ W := by omega
  have n : 0 ≤ W - i.w := by omega
  rcases h with h | h
  · have left := Int.mul_le_mul_of_nonneg_left h.1 nW
    have right := Int.mul_le_mul_of_nonneg_left h.2 hw
    rw [← Int.mul_assoc, Int.mul_comm W i.w, Int.mul_assoc] at left
    have non := Int.mul_nonneg (Int.le_of_lt pos) (Int.mul_nonneg n hc)
    unfold cost
    omega
  · have left := Int.mul_le_mul_of_nonneg_left h.1 n
    have right := Int.mul_le_mul_of_nonneg_left h.2 hw
    rw [Int.mul_add, ← Int.mul_assoc (W - i.w) a, Int.mul_comm (W - i.w) a,
      Int.mul_assoc a, ← Int.mul_assoc (W - i.w) i.w, Int.mul_comm (W - i.w) i.w,
      Int.mul_assoc i.w, Int.sub_mul W i.w i.z] at left
    rw [Int.mul_sub i.w Z] at right
    unfold cost
    omega

theorem collect (a W Z : Int) (rows : List Peer) (pos : 0 < a)
    (cert : ∀ i ∈ rows, Peak a W Z i) :
    W * sum Peer.z rows ≤ a * sum (cost W) rows + sum Peer.w rows * Z := by
  induction rows with
  | nil => simp [sum]
  | cons i rows ih =>
    have hi := one pos (cert i (by simp))
    have tail := ih (fun j m => cert j (List.mem_cons_of_mem _ m))
    simp only [sum, Int.mul_add, Int.add_mul]
    omega

theorem fluidBound (a W D : Int) (rows : List Peer) (pos : 0 < a)
    (weights : W = a + sum Peer.w rows)
    (recorded : W * D ≤ sum Peer.z rows)
    (cert : ∀ i ∈ rows, Peak a W (sum Peer.z rows) i) :
    W * D ≤ sum (cost W) rows := by
  have s := collect a W (sum Peer.z rows) rows pos cert
  rw [weights, Int.add_mul] at s
  rw [weights] at recorded ⊢
  have h : a * sum Peer.z rows ≤ a * sum (cost (a + sum Peer.w rows)) rows := by omega
  apply Classical.byContradiction
  intro bad
  have gt : sum (cost (a + sum Peer.w rows)) rows < sum Peer.z rows := by omega
  have := Int.mul_lt_mul_of_pos_left gt pos
  omega

-- Weighted mean certificate. x is a peer's virtual lead relative to K.
structure Lead where
  w : Int
  x : Int
  cap : Int

def accum (g : Lead → Int) : List Lead → Int
  | [] => 0
  | i :: is => g i + accum g is

def excess (M : Int) (i : Lead) := i.w * max 0 (i.cap - M)

theorem meanSum (M : Int) (xs : List Lead)
    (ok : ∀ i ∈ xs, 0 ≤ i.w ∧ i.x ≤ max M i.cap) :
    accum (fun i => i.w * i.x) xs ≤ accum Lead.w xs * M + accum (excess M) xs := by
  induction xs with
  | nil => simp [accum]
  | cons i xs ih =>
    obtain ⟨h, l⟩ := ok i (by simp)
    have t := ih (fun j m => ok j (List.mem_cons_of_mem _ m))
    have b := Int.mul_le_mul_of_nonneg_left
      (show i.x ≤ M + max 0 (i.cap - M) by omega) h
    rw [Int.mul_add] at b
    simp only [accum, Int.add_mul]
    change i.w * i.x + _ ≤ _ + (i.w * max 0 (i.cap - M) + _)
    omega

theorem meanBound (a M : Int) (xs : List Lead)
    (ok : ∀ i ∈ xs, 0 ≤ i.w ∧ i.x ≤ max M i.cap)
    (budget : accum (excess M) xs ≤ a * M) :
    accum (fun i => i.w * i.x) xs ≤ (a + accum Lead.w xs) * M := by
  have t := meanSum M xs ok
  rw [Int.add_mul]
  omega

end EEVDF.Fluid
