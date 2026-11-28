/- GID: D5/S3/Analytic/GoldenTomography/FinitePronyFourthMomentRange
   generality: G
   mirror-B: D5/B/S3/Analytic/GoldenTomography/FinitePronyFourthMomentRange
   mirror-E: none(waiver:exact-symbolic-construction)
   anchors: []
   utility: none
   digest: Fixing the first four positive Prony moments determines the exact range of the fifth. -/

import D5.S3.Analytic.GoldenTomography.FinitePronyHankelReconstruction
import OmegaMath.MeasureTheory.FiniteWeightedFourthMoment
import OmegaBuild.Commands

/-!
# The attainable fourth centered moments of positive Prony families

The normalized, centered scalar Prony coefficients in Chapter 14 §14.3
of *Omega Unification* have an exact fifth-coefficient range once the
first four have been prescribed.
-/

compile_only_with_mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analytic.GoldenTomography.FinitePronyFourthMomentRange

open D5.S3.Analytic.GoldenTomography.FinitePronyHankelReconstruction

/-- Positive real Prony data whose mass is one and whose mean is zero. -/
def HasMoments (n : ℕ) (A B v c d : ℝ) : Prop :=
  ∃ y w : Fin n → ℝ, Function.Injective y ∧
    (∀ i, -A < y i ∧ y i < B) ∧ (∀ i, 0 < w i) ∧
    pronyMoment y w 0 = 1 ∧ pronyMoment y w 1 = 0 ∧
    pronyMoment y w 2 = v ∧ pronyMoment y w 3 = c ∧ pronyMoment y w 4 = d

private theorem hasMoments_iff (n : ℕ) (A B v c d : ℝ) :
    HasMoments n A B v c d ↔
      Omega.MeasureTheory.FiniteWeightedFourthMoment.HasMoments n A B v c d := by
  simp only [HasMoments, Omega.MeasureTheory.FiniteWeightedFourthMoment.HasMoments,
    pronyMoment, pow_zero, pow_one, mul_one]

/-- The exact range and minimum pole count for the fifth normalized, centered
scalar Prony coefficient. -/
theorem finite_prony_fourth_moment_range {A B v c d : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hv : 0 < v) (hgap : v < A * B)
    (hc₁ : v * (v / A - A) < c) (hc₂ : c < v * (B - v / B)) :
    let L := v ^ 2 + c ^ 2 / v
    let U := A * B * v + (B - A) * c - ((B - A) * v - c) ^ 2 / (A * B - v)
    ((∃ n, HasMoments n A B v c d) ↔ L ≤ d ∧ d < U) ∧
    (∀ n, HasMoments n A B v c d → 2 ≤ n ∧ (n = 2 ↔ d = L)) ∧
    (d = L → HasMoments 2 A B v c d) ∧
    (L < d → d < U → HasMoments 3 A B v c d) := by
  simpa only [hasMoments_iff] using
    Omega.MeasureTheory.FiniteWeightedFourthMoment.finite_weighted_fourth_moment_range
      (d := d) hA hB hv hgap hc₁ hc₂

end D5.S3.Analytic.GoldenTomography.FinitePronyFourthMomentRange
