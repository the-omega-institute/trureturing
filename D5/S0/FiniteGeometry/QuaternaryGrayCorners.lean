/- GID: D5/S0/FiniteGeometry/QuaternaryGrayCorners
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/QuaternaryGrayCorners
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Gray coordinates preserve four-cycle distances and locate oriented corners. -/

module

public import Mathlib.InformationTheory.Hamming

/-!
# Gray coordinates on products of four-cycles

Writing a digit as 2g + p, use the high bit g and the discrepancy d = g XOR p.
The two binary coordinates distinguish the choice of corner from membership
in the middle box. The wrap from 3 to 0 is an edge of the same length as 0 to 1.
-/

@[expose] public section

namespace D5.S0.FiniteGeometry.QuaternaryGrayCorners

variable {ι : Type*}

/-- Encode one digit in cyclic Gray order. -/
def bits (a : Fin 4) : Bool × Bool :=
  let g := decide (2 ≤ a.val)
  (g, xor g (decide (a.val % 2 = 1)))

/-- Decode the pair of high and discrepancy bits. -/
def digit (g d : Bool) : Fin 4 :=
  if g then (if d then 2 else 3) else (if d then 1 else 0)

/-- High bit and discrepancy, in that order. -/
def gray (ι : Type*) : (ι → Fin 4) ≃ (ι → Bool) × (ι → Bool) where
  toFun x := (fun i => (bits (x i)).1, fun i => (bits (x i)).2)
  invFun b i := digit (b.1 i) (b.2 i)
  left_inv x := by
    exact funext fun i =>
      (by decide : ∀ a : Fin 4, digit (bits a).1 (bits a).2 = a) (x i)
  right_inv b := by
    have h : ∀ g d, bits (digit g d) = (g, d) := by decide
    exact Prod.ext (funext fun i => congrArg Prod.fst (h (b.1 i) (b.2 i)))
      (funext fun i => congrArg Prod.snd (h (b.1 i) (b.2 i)))

/-- Sum of shortest path lengths around the individual four-cycles. -/
def lee [Fintype ι] (x y : ι → Fin 4) : ℕ :=
  ∑ i, let gap := (x i).val - (y i).val + ((y i).val - (x i).val)
       min gap (4 - gap)

/-- Subtract one on each cyclic axis. -/
def turn (x : ι → Fin 4) (i : ι) : Fin 4 := x i + 3

/-- The Gray map splits the Lee distance into two ordinary Hamming distances. -/
theorem gray_distance [Fintype ι] (x y : ι → Fin 4) :
    lee x y = hammingDist (gray ι x).1 (gray ι y).1 +
      hammingDist (gray ι x).2 (gray ι y).2 := by
  simp only [lee, hammingDist, Finset.card_eq_sum_ones, Finset.sum_filter,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have column : ∀ a b : Fin 4,
      let gap := a.val - b.val + (b.val - a.val)
      min gap (4 - gap) =
        (if (bits a).1 ≠ (bits b).1 then 1 else 0) +
        (if (bits a).2 ≠ (bits b).2 then 1 else 0) := by decide
  exact column (x i) (y i)

/-- In the two binary words a turn exchanges the coordinates and negates the first output. -/
theorem gray_turn (x : ι → Fin 4) :
    gray ι (turn x) = (fun i => !(gray ι x).2 i, (gray ι x).1) := by
  have column : ∀ a : Fin 4, bits (a + 3) = (!(bits a).2, (bits a).1) := by decide
  exact Prod.ext (funext fun i => congrArg Prod.fst (column (x i)))
    (funext fun i => congrArg Prod.snd (column (x i)))

/-- The turn preserves the metric and carries precisely the diagonal to the upper corner. -/
theorem turn_geometry (x : ι → Fin 4) :
    (∀ [Fintype ι] (y : ι → Fin 4), lee (turn x) (turn y) = lee x y) ∧
      ((∀ i, 2 ≤ (turn x i).val) ↔ ∀ i, (x i).val / 2 = (x i).val % 2) := by
  constructor
  · intro _ y
    rw [gray_distance, gray_distance, gray_turn, gray_turn, Nat.add_comm]
    simp [hammingDist]
  · apply forall_congr'
    intro i
    exact (by decide : ∀ a : Fin 4, 2 ≤ (a + 3).val ↔ a.val / 2 = a.val % 2) (x i)

/-- Each oriented corner meets the middle box in exactly the specified word. -/
theorem middle_corner (x : ι → Fin 4) (s : ι → Bool) :
    ((∀ i, 1 ≤ (x i).val ∧ (x i).val ≤ 2) ∧ (gray ι x).1 = s) ↔
      x = (fun i => if s i then 2 else 1) := by
  rw [funext_iff, funext_iff (f := x), ← forall_and]
  apply forall_congr'
  intro i
  exact (by decide : ∀ (a : Fin 4) (b : Bool),
    ((1 ≤ a.val ∧ a.val ≤ 2) ∧ decide (2 ≤ a.val) = b) ↔
      a = (if b then 2 else 1)) (x i) (s i)

end D5.S0.FiniteGeometry.QuaternaryGrayCorners
