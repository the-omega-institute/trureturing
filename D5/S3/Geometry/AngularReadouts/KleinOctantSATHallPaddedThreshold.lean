/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATHallPaddedThreshold
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATHallPaddedThreshold
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: On nonnegative rational matrices the prescribed padded queries never give a positive full Hall value. A two-by-two Boolean example separates permanent positivity from the entire strict-threshold transcript. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATHallPaddedQueries

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATHallPaddedThreshold
set_option autoImplicit false

open Finset Polynomial KleinOctantSATBalancedCellPacking KleinOctantSATHallRectangles
open KleinOctantSATHallEdgeSieve KleinOctantSATHallPaddedRectangles KleinOctantSATHallPaddedQueries
open KleinOctantSATHallThreshold
variable {n : ℕ}

private theorem product_lower (A : Board n) (hA : ∀ i j, 0 ≤ A i j) (z : ℚ) (hz : 0 ≤ z)
    (D : Mask n) : 1 ≤ (maskProduct A D).eval z := by
  rw [maskProduct, eval_prod]
  apply Finset.one_le_prod₀
  intro p _
  simp only [eval_add, eval_one, eval_mul, eval_C, eval_X]
  exact le_add_of_nonneg_right (mul_nonneg (hA ..) hz)

/-- The empty deletion mask alone contributes at least the number of free auxiliary vertices. -/
theorem lower_bound (A : Board n) (hA : ∀ i j, 0 ≤ A i j) (z : ℚ) (hz : 0 ≤ z)
    (F : Mask n) : (F.card : ℚ) ≤ answer A z F := by
  classical
  rw [weighted]
  let term (D : Mask n) := (F.card.choose (D.card+1) : ℚ)*(maskProduct A D).eval z
  have nonneg (D : Mask n) : 0 ≤ term D :=
    mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (product_lower A hA z hz D))
  calc
    (F.card : ℚ) ≤ term ∅ := by
      simpa [term] using mul_le_mul_of_nonneg_left (product_lower A hA z hz ∅) (Nat.cast_nonneg (α:=ℚ) F.card)
    _ ≤ ∑ D : Mask n, term D := single_le_sum (fun D _ => nonneg D) (mem_univ _)

/-- Every prescribed strict positivity bit is false on every nonnegative matrix. -/
theorem nonpositive (A : Board n) (hA : ∀ i j, 0 ≤ A i j) (z : ℚ) (hz : 0 ≤ z)
    (d : Fin (2*n)) :
    MvPolynomial.aeval (entry A z (free n (d.val+1))) (polynomial (bank (n+n) n)) ≤ 0 := by
  have h := lower_bound A hA z hz (free n (d.val+1))
  rw [free_count (by omega), answer] at h
  push_cast at h
  linarith [Nat.cast_nonneg (α:=ℚ) d.val]

/-- The zero and identity Boolean matrices of order two have different permanents but
the same strict positivity bit in every padded query at every nonnegative node. -/
theorem binary_collision :
    (0 : Board 2).permanent = 0 ∧ (1 : Board 2).permanent = 1 ∧
    ∀ (z : ℚ), 0 ≤ z → ∀ d : Fin (2*2),
      (0 < MvPolynomial.aeval (entry (0 : Board 2) z (free 2 (d.val+1))) (polynomial (bank (2+2) 2))) ↔
      (0 < MvPolynomial.aeval (entry (1 : Board 2) z (free 2 (d.val+1))) (polynomial (bank (2+2) 2))) := by
  refine ⟨by simp, by simp, ?_⟩
  intro z hz d
  have hId : ∀ i j : Fin 2, 0 ≤ (1 : Board 2) i j := by
    intro i j
    by_cases eq : i=j <;> simp [Matrix.one_apply,eq]
  exact iff_of_false (not_lt.mpr (nonpositive (0 : Board 2) (by simp) z hz d))
    (not_lt.mpr (nonpositive (1 : Board 2) hId z hz d))


end D5.S3.Geometry.AngularReadouts.KleinOctantSATHallPaddedThreshold
