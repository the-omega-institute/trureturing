/- GID: D5/S3/Analytic/GoldenTomography/FinitePronyMomentCollision
   generality: G
   mirror-B: D5/B/S3/Analytic/GoldenTomography/FinitePronyMomentCollision
   mirror-E: none(waiver:exact-symbolic-construction)
   anchors: []
   utility: none
   digest: Disjoint positive pole families of equal order with a common maximal moment prefix. -/

import D5.S3.Analytic.GoldenTomography.FinitePronyHankelReconstruction
import OmegaMath.MeasureTheory.FinitePositiveMomentCollision

/-!
# Equal-order collisions in scalar Prony observations

In the scalar moment model used in *Omega Unification*, §14.3, identical
square Hankel sections can detect the same pole count for disjoint supports.
One more coefficient separates the two explicitly constructed families.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analytic.GoldenTomography.FinitePronyMomentCollision

open FinitePronyHankelReconstruction

/-- The first $2m+1$ scalar Prony moments allow positive probability families
with $m+1$ poles each and disjoint rational supports, with an exact next gap. -/
theorem finite_prony_moment_collision (m : ℕ) {h : ℚ}
    (hh : 0 < h) (hcap : (↑(2 * m + 1 : ℕ) : ℚ) * h < 1) :
    ∃ x y u v : Fin (m + 1) → ℚ,
      Function.Injective x ∧ Function.Injective y ∧
      (∀ i j, x i ≠ y j) ∧
      (∀ i, x i ∈ Set.Ico (0 : ℚ) 1 ∧ y i ∈ Set.Ico (0 : ℚ) 1) ∧
      (∀ i, 0 < u i ∧ 0 < v i) ∧ pronyMoment x u 0 = 1 ∧ pronyMoment y v 0 = 1 ∧
      (∀ k < 2 * m + 1, pronyMoment x u k = pronyMoment y v k) ∧
      pronyMoment y v (2 * m + 1) - pronyMoment x u (2 * m + 1) =
        (↑(2 * m + 1).factorial : ℚ) * h ^ (2 * m + 1) / 2 ^ (2 * m) := by
  simpa [pronyMoment] using
    Omega.MeasureTheory.FinitePositiveMomentCollision.exists_positive_moment_collision m hh hcap

end D5.S3.Analytic.GoldenTomography.FinitePronyMomentCollision
