module

public import EEVDF.Bound

@[expose] public section

/-! Lift the arbitrary-list budget to history-dependent bounds, tracking
the actual endpoint of each earlier request in the same active spell.
The clock and tag units are identical. Service is weight times tag units. -/

namespace EEVDF.Bound

structure Past where
  deadline : Int
  finishTag : Int

def announced (x : Row) := x.w * (x.d - x.e)

def used (x : Row) := x.w * (x.v - x.e)

def pastMax (ds : List Past) (d : Int) := ds.foldr (fun z a => max z.deadline a) d

def compatible (x : Row) (B : Int) (ds : List Past) :=
  ∀ z ∈ ds, z.finishTag ≤ x.e ∧ x.w * (z.deadline - z.finishTag) ≤ B

theorem tagRange {x : Row} {B : Int} {ds : List Past}
    (valid : compatible x B ds) :
    x.d ≤ pastMax ds x.d ∧ x.w * (pastMax ds x.d - x.e) ≤ max (announced x) B := by
  induction ds with
  | nil => simp [pastMax, announced]; omega
  | cons z zs ih =>
    obtain ⟨le, bnd⟩ := ih (fun a ha => valid a (List.mem_cons_of_mem z ha))
    obtain ⟨e, disc⟩ := valid z (by simp)
    change x.d ≤ max z.deadline (pastMax zs x.d) ∧
      x.w * (max z.deadline (pastMax zs x.d) - x.e) ≤ max (announced x) B
    have sub := Int.mul_le_mul_of_nonneg_left (show z.deadline - x.e ≤ z.deadline - z.finishTag by omega)
      (Int.le_of_lt x.pos)
    constructor
    · omega
    · by_cases h : z.deadline ≤ pastMax zs x.d
      · rw [show max z.deadline (pastMax zs x.d) = pastMax zs x.d by omega]; exact bnd
      · rw [show max z.deadline (pastMax zs x.d) = z.deadline by omega]; omega

theorem current {D H V B : Int} {x : Row} {xs : List Row} {ds : List Past}
    (hp : 0 < H) (hist : History D H 0 V (x :: xs))
    (active : ∀ r ∈ xs, r.a ≤ V) (valid : compatible x B ds)
    (cut : D = pastMax ds x.d) :
    (x.w + pool D xs) * lag V x <
      pool D xs * (max (announced x) B - used x) + x.w * H := by
  obtain ⟨le, bnd⟩ := tagRange valid
  rw [← cut] at le bnd
  have s : x.w * (D - x.v) ≤ max (announced x) B - used x := by
    unfold used
    rw [Int.mul_sub] at bnd
    rw [Int.mul_sub, Int.mul_sub x.w x.v]
    omega
  simpa only [Int.add_zero] using weighted hp (Int.le_refl 0) hist active le s

-- For fixed membership, W*(V-x.d) equals time minus real deadline.
-- The left side is w times lateness, evaluated at the completion snapshot.
theorem lateness {D H V B : Int} {x : Row} {xs : List Row} {ds : List Past}
    (hp : 0 < H) (hist : History D H 0 V (x :: xs))
    (active : ∀ r ∈ xs, r.a ≤ V) (valid : compatible x B ds)
    (cut : D = pastMax ds x.d) :
    x.w * ((x.w + pool D xs) * (V - x.d)) <
      x.w * (H - (announced x - used x)) + pool D xs * max 0 (B - announced x) := by
  have a := current hp hist active valid cut
  have eq : x.w * (V - x.d) = lag V x - (announced x - used x) := by
    simp only [lag, announced, used, Int.mul_sub]
    omega
  have b : max (announced x) B - used x =
      max 0 (B - announced x) + (announced x - used x) := by omega
  rw [b, Int.mul_add (pool D xs)] at a
  rw [← Int.mul_assoc, Int.mul_comm x.w, Int.mul_assoc, eq,
      Int.mul_sub (x.w + pool D xs), Int.add_mul x.w (pool D xs) (announced x - used x),
      Int.mul_sub x.w H]
  omega

end EEVDF.Bound
