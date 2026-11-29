/- GID: D5/S3/Analytic/RHMassPreservingQuadraticBound
   generality: G
   mirror-B: D5/B/S3/Analytic/RHMassPreservingQuadraticBound
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   digest: Two-sided quadratic-form bound with a fixed constant probe -/

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace D5.S3.Analytic.RHMassPreservingQuadraticBound

/-- A symmetric two-dimensional form with vanishing first diagonal entry has a two-sided
quadratic-form bound exactly when its off-diagonal square and second diagonal satisfy
one scalar inequality. This is the residual form for a mass-preserving affine rule. -/
theorem mass_preserving_quadratic_bound_iff (ε b c : ℝ) (hε : 0 < ε) :
    (∀ x y : ℝ, |2 * b * x * y + c * y ^ 2| ≤ ε * (x ^ 2 + y ^ 2)) ↔
      b ^ 2 + ε * |c| ≤ ε ^ 2 := by
  constructor
  · intro h
    have hupper : ε * (b ^ 2 + ε * c) ≤ ε * ε ^ 2 := by
      have hc := (abs_le.mp (h b ε)).2
      nlinarith only [hc]
    have hlower : ε * (b ^ 2 + ε * (-c)) ≤ ε * ε ^ 2 := by
      have hc := (abs_le.mp (h (-b) ε)).1
      nlinarith only [hc]
    rcases le_total 0 c with hc | hc
    · simpa only [abs_of_nonneg hc] using (mul_le_mul_iff_of_pos_left hε).mp hupper
    · simpa only [abs_of_nonpos hc] using (mul_le_mul_iff_of_pos_left hε).mp hlower
  · intro h x y
    have hnegAbs : -c ≤ |c| := by simpa only [abs_neg] using (le_abs_self (-c))
    have hupper : b ^ 2 + ε * c ≤ ε ^ 2 := by
      have hc := mul_le_mul_of_nonneg_left (le_abs_self c) hε.le
      nlinarith only [hc, h]
    have hlower : b ^ 2 + ε * (-c) ≤ ε ^ 2 := by
      have hc := mul_le_mul_of_nonneg_left hnegAbs hε.le
      nlinarith only [hc, h]
    apply abs_le.mpr
    constructor
    · apply (mul_le_mul_iff_of_pos_left hε).mp
      have hrem : 0 ≤ (ε ^ 2 - b ^ 2 - ε * (-c)) * y ^ 2 :=
        mul_nonneg (by nlinarith only [hlower]) (sq_nonneg y)
      nlinarith only [hrem, sq_nonneg (ε * x + b * y)]
    · apply (mul_le_mul_iff_of_pos_left hε).mp
      have hrem : 0 ≤ (ε ^ 2 - b ^ 2 - ε * c) * y ^ 2 :=
        mul_nonneg (by nlinarith only [hupper]) (sq_nonneg y)
      nlinarith only [hrem, sq_nonneg (ε * x - b * y)]

end D5.S3.Analytic.RHMassPreservingQuadraticBound
