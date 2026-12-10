/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATArrowBoardDifference
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATArrowBoardDifference
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Factor the difference of two actual board curves with identical lower rows. Each difference of signed top weights is multiplied by the product that omits its column. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATWeightedArrowSamples

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATArrowBoardDifference
open Finset Polynomial
open KleinOctantSATArrowBoardModels (I)
open KleinOctantSATArrowBoardSum (matrix top)
open KleinOctantSATTwoClauseRookCurve (curve)
set_option autoImplicit false
variable {d : ℕ}

def omitted (t : ℚ) (j : I d) := ∏ i ∈ univ.erase j, (1+t+(i.val:ℚ))

theorem difference (a b : I d → ℚ) (t : ℚ) :
    (curve (matrix a)).eval t-(curve (matrix b)).eval t=
      ∑ j,(top a t (some j)-top b t (some j))*omitted t j := by
  let w (i : I d) := (i.val:ℚ)
  have hw (i : I d) : 0≤w i := Nat.cast_nonneg _
  rw [KleinOctantSATWeightedArrowSamples.evaluate a w rfl hw,
    KleinOctantSATWeightedArrowSamples.evaluate b w rfl hw]
  simp only [sub_mul,sum_sub_distrib,omitted,KleinOctantSATWeightedArrowSamples.omitted,w]
  ring

end D5.S3.Geometry.AngularReadouts.KleinOctantSATArrowBoardDifference
