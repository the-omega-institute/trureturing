/- GID: D5/S3/Geometry/WrappedGyroscope/CappedWinding
   generality: G
   mirror-B: D5/B/S3/Geometry/WrappedGyroscope/CappedWinding
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The cap's fractional part selects a globally minimizing wrapped winding sector. -/

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace D5.S3.Geometry.WrappedGyroscope.CappedWinding

noncomputable section

/-- An admissible pair of half-means and the integer counted by the wrapped gyro. -/
def Admissible (A x y : ℝ) (m : ℤ) : Prop :=
  0 < x ∧ x ≤ A ∧ 0 < y ∧ y ≤ A ∧ 3*y-x = 4*(m:ℝ)

/-- The optimum among all integer windings and capped positive half-means. The smaller
coordinate loses the smaller of two cap deficits, with both sectors available at a tie. -/
theorem capped_winding_optimum (A : ℝ) (hA : 0 < A) (cost : ℝ → ℝ)
    (hc : AntitoneOn cost (Set.Ioi 0)) :
    let k : ℤ := ⌊A/2⌋
    let r : ℝ := A/2-k
    let b : ℝ := A-min (4*r/3) (4*(1-r))
    (r ≤ 3/4 → Admissible A A b k) ∧
    (3/4 ≤ r → Admissible A b A (k+1)) ∧
    ∀ (x y : ℝ) (m : ℤ), Admissible A x y m → cost A + cost b ≤ cost x + cost y := by
  dsimp only
  let k : ℤ := ⌊A/2⌋
  let r : ℝ := A/2-k
  let l : ℝ := 4*r/3
  let u : ℝ := 4*(1-r)
  let b := A-min l u
  change (r ≤ 3/4 → Admissible A A b k) ∧
    (3/4 ≤ r → Admissible A b A (k+1)) ∧
    ∀ x y m, Admissible A x y m → cost A+cost b ≤ cost x+cost y
  have hk : (k:ℝ) ≤ A/2 := Int.floor_le _
  have hk' : A/2 < (k:ℝ)+1 := Int.lt_floor_add_one _
  have hk0 : 0 ≤ k := Int.floor_nonneg.mpr (by linarith)
  have hr0 : 0 ≤ r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hkr : (k:ℝ)+r = A/2 := by dsimp [r]; ring
  have hk0' : 0 ≤ (k:ℝ) := by exact_mod_cast hk0
  have low : 0 < A-l := by dsimp [l]; linarith
  have hb : 0 < b := by dsimp [b]; linarith [min_le_left l u]
  have hba : b ≤ A := by
    have : 0 ≤ min l u := le_min (by dsimp [l]; linarith) (by dsimp [u]; linarith)
    dsimp [b]; linarith
  constructor
  · intro h
    have hle : l ≤ u := by dsimp [l,u]; linarith
    refine ⟨hA, le_rfl, hb, hba, ?_⟩
    dsimp [b]; rw [min_eq_left hle]; dsimp [l]; linarith
  constructor
  · intro h
    have hle : u ≤ l := by dsimp [l,u]; linarith
    refine ⟨hb, hba, hA, le_rfl, ?_⟩
    dsimp [b]; rw [min_eq_right hle]; dsimp [u]; push_cast; linarith
  · intro x y m ⟨hx, hxa, hy, hya, winding⟩
    by_cases hm : m ≤ k
    · have hm' : (m:ℝ) ≤ k := by exact_mod_cast hm
      have hyb : y ≤ b := by
        have : y ≤ A-l := by dsimp [l]; linarith
        dsimp [b]; linarith [min_le_left l u]
      exact add_le_add (hc hx hA hxa) (hc hy hb hyb)
    · have hm' : (k:ℝ)+1 ≤ m := by exact_mod_cast (show k+1 ≤ m by omega)
      have hxb : x ≤ b := by
        have : x ≤ A-u := by dsimp [u]; linarith
        dsimp [b]; linarith [min_le_right l u]
      simpa [add_comm] using add_le_add (hc hy hA hya) (hc hx hb hxb)

end
end D5.S3.Geometry.WrappedGyroscope.CappedWinding
