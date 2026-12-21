module

public import Std

@[expose] public section

/-! Two peer slots, with one zero-weight slot for the two-client case.
Fix a cutoff D and the tracked task's FINAL service c. Project away
tracked turns (they leave both peer rows unchanged). In a peer row we
need only service and the Boolean "current deadline at most D". -/

namespace EEVDF.Population

structure Peer (w D : Int) where
  s : Int
  early : Bool
  safe : early = true ∨ w = 0 → s ≤ w * D

def cover {w D : Int} (y : Peer w D) := if y.early then w * D else y.s

theorem below {w D : Int} (y : Peer w D) : y.s ≤ cover y := by
  unfold cover
  split
  · exact y.safe (Or.inl (by assumption))
  · omega

-- A late selection finds K and any early peer ineligible. Since K's
-- current service is at most c and exceeds f*V, conservation implies
-- y.s+z.s ≤ (g+h)*V. A crossing uses the final-turn residual bound.
inductive Update (f g h D q H c : Int) (y : Peer g D) (z : Peer h D)
    (u : Peer g D) : Prop
  | regular (early : y.early = true) (paid : u.s ≤ g * D)
  | late (V : Int) (behind : f * V ≤ c) (other : y.s + z.s ≤ (g + h) * V)
    (loses : z.early = true → h * V ≤ z.s)
    (same : u.early = false → u.s - y.s ≤ q)
    (cross : u.early = true → g * D - y.s ≤ H)

inductive Path (f g h D q H c : Int) : Peer g D → Peer h D → Prop
  | start {y z} : y.s ≤ g * D → z.s ≤ h * D → Path f g h D q H c y z
  | left {y z u} : Path f g h D q H c y z → Update f g h D q H c y z u →
      Path f g h D q H c u z
  | right {y z u} : 0 < h → Path f g h D q H c y z → Update f h g D q H c z y u →
      Path f g h D q H c y u

def cost {g h D : Int} (f c : Int) (y : Peer g D) (z : Peer h D) :=
  f * (cover y + cover z) - (g + h) * c

theorem safeCost {f g h D q c : Int} {y : Peer g D} {z : Peer h D}
    (fp : 0 ≤ f) (gp : 0 ≤ g) (hp : 0 ≤ h) (rem : f * D ≤ c + q)
    (a : cover y ≤ g * D) (b : cover z ≤ h * D) : cost f c y z ≤ (g + h) * q := by
  have r := Int.mul_le_mul_of_nonneg_left rem (show 0 ≤ g + h by omega)
  have m := Int.mul_le_mul_of_nonneg_left (Int.add_le_add a b) fp
  rw [← Int.add_mul, ← Int.mul_assoc, Int.mul_comm f (g + h), Int.mul_assoc] at m
  rw [Int.mul_add] at r
  unfold cost
  omega

theorem one {f g h D q H c L : Int} {y u : Peer g D} {z : Peer h D}
    (fp : 0 ≤ f) (gp : 0 ≤ g) (hp : 0 ≤ h) (qp : 0 ≤ q) (rem : f * D ≤ c + q)
    (base : (g + h) * q ≤ L) (solo : f * q + h * q ≤ L)
    (both : 0 < g → 0 < h → f * H ≤ L) (positive : 0 < g)
    (prior : cost f c y z ≤ L) (step : Update f g h D q H c y z u) :
    cost f c u z ≤ L := by
  cases step with
  | regular early paid =>
    have m : cover u ≤ cover y := by
      simp only [cover, early, ite_true]
      split <;> omega
    have := Int.mul_le_mul_of_nonneg_left (Int.add_le_add m (Int.le_refl (cover z))) fp
    unfold cost at *
    omega
  | late V behind other loses same cross =>
    have gv := Int.mul_le_mul_of_nonneg_left behind gp
    have hv := Int.mul_le_mul_of_nonneg_left behind hp
    have hd := Int.mul_le_mul_of_nonneg_left rem hp
    rw [Int.mul_add] at hd
    have baseV : f * (y.s + z.s) ≤ (g + h) * c := by
      have m := Int.mul_le_mul_of_nonneg_left other fp
      rw [← Int.mul_assoc, Int.mul_comm f (g + h), Int.mul_assoc] at m
      exact Int.le_trans m (Int.mul_le_mul_of_nonneg_left behind (by omega))
    cases flag : u.early with
    | false =>
      have cap := same flag
      have inc := Int.mul_le_mul_of_nonneg_left (show u.s ≤ y.s + q by omega) fp
      have old : f * (y.s + cover z) ≤ (g + h) * c + h * q := by
        cases hz : z.early with
        | false =>
          simp only [cover, hz, Bool.false_eq_true, ite_false]
          have := Int.mul_nonneg hp qp
          omega
        | true =>
          have lo := loses hz
          rw [Int.add_mul] at other
          have m := Int.mul_le_mul_of_nonneg_left (show y.s ≤ g * V by omega) fp
          rw [← Int.mul_assoc, Int.mul_comm f g, Int.mul_assoc] at m
          simp only [cover, hz, ite_true]
          rw [Int.mul_add, ← Int.mul_assoc f h, Int.mul_comm f h, Int.mul_assoc h f, Int.add_mul]
          omega
      simp only [cost, cover, flag, Bool.false_eq_true, ite_false]
      unfold cover at old
      rw [Int.mul_add] at inc old ⊢
      omega
    | true =>
      by_cases s : z.early = true ∨ h = 0
      · have a : cover u ≤ g * D := by simp [cover, flag]
        have b : cover z ≤ h * D := by
          have := z.safe s
          unfold cover
          split <;> omega
        exact Int.le_trans (safeCost fp gp hp rem a b) base
      · have outside : z.early = false := by cases e : z.early <;> simp_all
        have lim := both positive (by omega)
        have cap := cross flag
        have m := Int.mul_le_mul_of_nonneg_left (show g * D + z.s ≤ y.s + z.s + H by omega) fp
        rw [Int.mul_add f (y.s + z.s)] at m
        simp only [cost, cover, flag, outside, Bool.false_eq_true, ite_false, ite_true]
        omega

theorem symmetry {g h D : Int} (f c : Int) (y : Peer g D) (z : Peer h D) :
    cost f c y z = cost f c z y := by
  unfold cost
  rw [Int.add_comm g h, Int.add_comm (cover y)]

theorem bound {f g h D q H c L : Int} {y : Peer g D} {z : Peer h D}
    (fp : 0 ≤ f) (gp : 0 < g) (hp : 0 ≤ h) (qp : 0 ≤ q) (rem : f * D ≤ c + q)
    (base : (g + h) * q ≤ L) (left : f * q + h * q ≤ L)
    (right : 0 < h → f * q + g * q ≤ L) (both : 0 < h → f * H ≤ L)
    (path : Path f g h D q H c y z) : cost f c y z ≤ L := by
  induction path with
  | @start y z a b =>
    apply Int.le_trans _ base
    apply safeCost fp (by omega) hp rem
    · unfold cover; split <;> omega
    · unfold cover; split <;> omega
  | left _ step ih =>
    exact one fp (by omega) hp qp rem base left (fun _ => both) gp ih step
  | @right y z u ph _ step ih =>
    rw [symmetry] at ih ⊢
    rw [Int.add_comm] at base
    exact one fp hp (by omega) qp rem base (right ph) (fun _ _ => both ph) ph ih step

theorem service {f g h D V c : Int} {y : Peer g D} {z : Peer h D}
    (fp : 0 ≤ f) (conserve : (f + g + h) * V = c + y.s + z.s) :
    (f + g + h) * (f * V - c) ≤ cost f c y z := by
  have b := Int.mul_le_mul_of_nonneg_left (Int.add_le_add (below y) (below z)) fp
  unfold cost
  rw [Int.mul_sub, ← Int.mul_assoc, Int.mul_comm (f + g + h) f, Int.mul_assoc, conserve,
      show f + g + h = f + (g + h) by omega, Int.add_mul] <;>
      simp only [Int.mul_add] at b ⊢ <;> omega

theorem two {f g D q H c V : Int} {y : Peer g D} {z : Peer 0 D}
    (fp : 0 < f) (gp : 0 < g) (qp : 0 < q) (rem : f * D ≤ c + q)
    (path : Path f g 0 D q H c y z) (conserve : (f + g) * V = c + y.s + z.s) :
    (f + g) * (f * V - c) ≤ max (g * q) (f * q) := by
  have a := bound (L := max (g * q) (f * q)) (by omega) gp (by omega) (by omega)
    rem (by simp; omega) (by simp; omega) (by omega) (by omega) path
  have b := service (y := y) (z := z) (f := f) (c := c) (V := V) (by omega) (by simpa using conserve)
  simpa only [Int.add_zero] using Int.le_trans b a

theorem three {f g h D q H c V : Int} {y : Peer g D} {z : Peer h D}
    (fp : 0 < f) (gp : 0 < g) (hp : 0 < h) (qp : 0 < q) (rem : f * D ≤ c + q)
    (path : Path f g h D q H c y z) (conserve : (f + g + h) * V = c + y.s + z.s) :
    (f + g + h) * (f * V - c) ≤ max ((f + g + h) * q) (f * H) := by
  have fq := Int.mul_pos fp qp
  have gq := Int.mul_pos gp qp
  have hq := Int.mul_pos hp qp
  have a := bound (L := max ((f + g + h) * q) (f * H)) (by omega) gp (by omega) (by omega)
    rem (by simp only [Int.add_mul]; omega) (by simp only [Int.add_mul]; omega)
    (by simp only [Int.add_mul]; omega) (by omega) path
  exact Int.le_trans (service (by omega) conserve) a

end EEVDF.Population
