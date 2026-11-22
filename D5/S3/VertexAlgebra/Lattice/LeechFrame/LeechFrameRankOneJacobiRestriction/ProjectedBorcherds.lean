/- GID: D5/S3/VertexAlgebra/Lattice/LeechFrame/LeechFrameRankOneJacobiRestriction/ProjectedBorcherds
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/Lattice/LeechFrame/LeechFrameRankOneJacobiRestriction/ProjectedBorcherds
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Finite mixed Jacobi on the literal rank-one twisted sectors. -/

import D5.S3.VertexAlgebra.Lattice.LeechFrame.LeechFrameRankOneJacobiRestriction.SectorMaps

/-! Restrict the ambient finite mixed Borcherds identity to the standard rank-one sectors. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace D5.S3.VertexAlgebra.LeechFrameRankOneJacobiRestriction

noncomputable section

open ActualLeechHyperbolic (leechData)
open ActualLeechNormFourFrame (Index)
open ActualLeechHalfFockTensorSplit (ComplementPolynomial polynomialSign)
open ActualLeechOddCurrentComplementaryCommutation (MixedJacobi twistedModes)
open ActualCoordinateDiagonalCurrent (oddCoordinate oddModes)
open HalfFock.LatticeHalfFockParityField (paritySpace fixedParitySlice)
open IntertwinerZhuTop (Modes Borcherds)
open LatticeHalfFockChargedTensorCoefficients (ActualGround)
open LatticeInvolution (FixedCarrier)
open RankOneTwistedTopDetection (Sector paritySign sectorModes)
open TwistedGround.Orbifold.NativeOddTwistedIntertwiner (OddCarrier Twisted)
open scoped VertexOperator

open private scale_ne_zero from
  D5.S3.VertexAlgebra.Lattice.LeechFrame.LeechFrameRankOneJacobiRestriction.OddSource

local notation "nativeSign" =>
  TwistedGround.Orbifold.NativeOddTwistedIntertwiner.paritySign

variable {hu : IsUnit leechData.G.det}

private def parityInclusion {s₁ s₂ : ℂ} (h : s₁ = s₂) :
    paritySpace leechData hu s₁ →ₗ[ℂ] paritySpace leechData hu s₂ :=
  Submodule.inclusion (le_of_eq (congrArg (paritySpace leechData hu) h))

private theorem parityInclusion_fixedSlice {s₁ s₂ : ℂ} (h : s₁ = s₂)
    (u : FixedCarrier leechData) (n : ℤ) (x : paritySpace leechData hu s₁) :
    parityInclusion h (((fixedParitySlice leechData hu s₁ u)[[n]]) x) =
      ((fixedParitySlice leechData hu s₂ u)[[n]]) (parityInclusion h x) := by
  subst s₂
  have hx : parityInclusion rfl x = x := Subtype.ext rfl
  rw [hx]
  exact Subtype.ext rfl

variable {i : Fin leechData.rank} {a : ℂ}
  {gIn gOut : ActualGround leechData hu} {eIn eOut : ℕ} {bIn bOut : Bool}
  (ha : a ^ 2 * (leechData.G i i : ℂ) = 1)
  (hgIn : gIn ≠ 0) (hgOut : gOut ≠ 0) (heIn : eIn < 2) (heOut : eOut < 2)
  (c : Index) (k : ComplementPolynomial c) (z : ActualGround leechData hu)
  (q : ComplementPolynomial c →ₗ[ℂ] ℂ) (r : ActualGround leechData hu →ₗ[ℂ] ℂ)
  (t : ℂ) (ht : t * t = 1)
  (hk : polynomialSign _ k = t • k) (hq : ∀ v, q (polynomialSign _ v) = t * q v)
  (hIn : nativeSign bIn = paritySign eIn * t) (hOut : nativeSign bOut = paritySign eOut * t)
  (I : Modes (OddCarrier leechData) (Twisted leechData hu bIn) (Twisted leechData hu bOut))

local notation "inputMap" =>
  LinearMap.comp (parityInclusion (Eq.symm hIn))
    (sectorInput (scale_ne_zero ha) hgIn heIn c k z t hk)
local notation "outputMap" =>
  LinearMap.comp (sectorOutput (scale_ne_zero ha) hgOut heOut c q r t hq ht)
    (parityInclusion hOut)

/-- Restrict the odd source and twisted input, then contract the full twisted output. -/
def projectedModes :
    Modes (oddCoordinate leechData i) (Sector leechData hu i a gIn eIn)
      (Sector leechData hu i a gOut eOut) :=
  fun n => ((I n).compl₁₂ (oddSource ha c) inputMap).compr₂ outputMap

/-- All three coefficient families have finite support and obey mixed Jacobi on the literal
rank-one sectors with their standard-coordinate actions. -/
theorem projectedBorcherds (hI : MixedJacobi I) :
    let hn : a * (a * (leechData.G i i : ℂ)) = 1 := by
      simpa only [pow_two, mul_assoc] using ha
    Borcherds (oddModes leechData i) (sectorModes hn heIn) (sectorModes hn heOut)
      (projectedModes ha hgIn hgOut heIn heOut c k z q r t ht hk hq hIn hOut I) := by
  intro hn
  refine Borcherds.project hI (fixedSource ha c) (oddSource ha c) inputMap outputMap
    (oddSource_mode ha c) ?_ ?_
  · intro n u v
    change
      parityInclusion hIn.symm
          (sectorInput (scale_ne_zero ha) hgIn heIn c k z t hk (sectorModes hn heIn n u v)) =
        ((fixedParitySlice leechData hu (nativeSign bIn) (fixedSource ha c u))[[n]])
          (parityInclusion hIn.symm (sectorInput (scale_ne_zero ha) hgIn heIn c k z t hk v))
    rw [← parityInclusion_fixedSlice]
    exact congrArg (parityInclusion hIn.symm)
      (sectorInput_mode (scale_ne_zero ha) hgIn heIn c k z t hk hn n u v)
  · intro n u x
    change sectorOutput (scale_ne_zero ha) hgOut heOut c q r t hq ht
        (parityInclusion hOut
          (((fixedParitySlice leechData hu (nativeSign bOut) (fixedSource ha c u))[[n]]) x)) =
      sectorModes hn heOut n u
        (sectorOutput (scale_ne_zero ha) hgOut heOut c q r t hq ht (parityInclusion hOut x))
    rw [parityInclusion_fixedSlice]
    exact sectorOutput_mode (scale_ne_zero ha) hgOut heOut c q r t hq ht hn n u
      (parityInclusion hOut x)

end
end D5.S3.VertexAlgebra.LeechFrameRankOneJacobiRestriction
