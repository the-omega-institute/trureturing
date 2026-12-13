/- GID: D5/S3/VertexAlgebra/Lattice/LeechFrame/LeechFrameRankOneJacobiRestriction/ProjectedCovariance
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/Lattice/LeechFrame/LeechFrameRankOneJacobiRestriction/ProjectedCovariance
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Actual L₀ covariance of the projected diagonal rank-one modes. -/

import D5.S3.VertexAlgebra.Lattice.LeechFrame.LeechFrameRankOneJacobiRestriction.SectorEnergy
import D5.S3.VertexAlgebra.Lattice.LeechFrame.LeechFrameRankOneJacobiRestriction.ProjectedBorcherds

/-! The same spectator energy is added to the input and subtracted from the output. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace D5.S3.VertexAlgebra.LeechFrameRankOneJacobiRestriction

noncomputable section

open ActualLeechHyperbolic (leechData)
open ActualLeechNormFourFrame (Index)
open ActualLeechHalfFockTensorSplit (Complement polynomialSign)
open ActualLeechOddCurrentComplementaryCommutation (MixedJacobi)
open ActualCoordinateDiagonalCurrent
  (oddCoordinate oddGrade current diagonal_top_current jEigenvalue localWeight)
open HalfFock.LatticeHalfFockParityField (paritySpace)
open IntertwinerZhuTop (Modes Shifts topMode)
open LatticeHalfFockChargedTensorCoefficients (ActualGround)
open LatticeHalfFockGradedTrace (actualTensorL0)
open RankOneTwistedTopDetection (Sector paritySign sectorGrade mem_sectorGrade_iff lowestWeight)
open TwistedGround.Orbifold.NativeOddTwistedIntertwiner (OddCarrier Twisted)
open MvPolynomial (monomial lcoeff)

open private scale_ne_zero from
  D5.S3.VertexAlgebra.Lattice.LeechFrame.LeechFrameRankOneJacobiRestriction.OddSource
open private parityInclusion from
  D5.S3.VertexAlgebra.Lattice.LeechFrame.LeechFrameRankOneJacobiRestriction.ProjectedBorcherds

variable {hu : IsUnit leechData.G.det} {i : Fin leechData.rank} {a : ℂ}
  {g : ActualGround leechData hu} {e : ℕ} {b : Bool}
  (ha : a ^ 2 * (leechData.G i i : ℂ) = 1) (hg : g ≠ 0) (he : e < 2)
  (c : Index) (d : (Complement c × ℕ) →₀ ℕ) (z : ActualGround leechData hu)
  (r : ActualGround leechData hu →ₗ[ℂ] ℂ) (t : ℂ) (ht : t * t = 1)
  (hk : polynomialSign _ (monomial d 1) = t • monomial d 1)
  (hq : ∀ v, lcoeff ℂ d (polynomialSign _ v) = t * lcoeff ℂ d v)
  (hsign : TwistedGround.Orbifold.NativeOddTwistedIntertwiner.paritySign b = paritySign e * t)
  (I : Modes (OddCarrier leechData) (Twisted leechData hu b) (Twisted leechData hu b))

local notation "projected" =>
  projectedModes ha hg hg he he c (monomial d 1) z (lcoeff ℂ d) r t ht hk hq hsign hsign I
local notation "G" => sectorGrade leechData hu i a g e

variable (hCov : ∀ (j n : ℤ) (u : oddCoordinate leechData i), u ∈ oddGrade leechData i j →
  ∀ (x : Twisted leechData hu b) (lam : ℂ), actualTensorL0 leechData hu x.val = lam • x.val →
    actualTensorL0 leechData hu (I n (oddSource ha c u) x).val =
      (lam + ((j : ℂ) - (n : ℂ) - 1)) • (I n (oddSource ha c u) x).val)

private theorem parityInclusion_val {s₁ s₂ : ℂ} (h : s₁ = s₂)
    (x : paritySpace leechData hu s₁) : (parityInclusion h x).val = x.val := by
  subst s₂
  rfl

section EqualEnergy

variable (dOut : (Complement c × ℕ) →₀ ℕ)
  (hqOut : ∀ v, lcoeff ℂ dOut (polynomialSign _ v) = t * lcoeff ℂ dOut v)

local notation "projectedBetween" =>
  projectedModes ha hg hg he he c (monomial d 1) z (lcoeff ℂ dOut) r
    t ht hk hqOut hsign hsign I

set_option maxHeartbeats 1000000 in
-- The mode evaluation checks both parity inclusions.
include hCov in
/-- Ambient eigenvalue covariance in the declared integer labeling descends to the literal
sector grading when the input and output complementary monomials have equal energy. -/
theorem projectedModes_shifts_of_equal_energy (hEnergy : spectatorEnergy d = spectatorEnergy dOut) :
    Shifts projectedBetween (oddGrade leechData i) G G := by
  intro j m n u v huGrade hvGrade
  apply mem_sectorGrade_iff.mpr
  let lam : ℂ := lowestWeight leechData e + (m : ℂ)
  let input := sectorInput (scale_ne_zero ha) hg he c (monomial d 1) z t hk v
  let x := parityInclusion hsign.symm input
  have hx : actualTensorL0 leechData hu x.val = (lam + spectatorEnergy d) • x.val := by
    simpa only [x, parityInclusion_val] using
      sectorInput_eigenvalue (scale_ne_zero ha) hg he c d z t hk v lam
        (mem_sectorGrade_iff.mp hvGrade)
  let raw := I n (oddSource ha c u) x
  let y := parityInclusion hsign raw
  let weight := (lam + spectatorEnergy d) + ((j : ℂ) - (n : ℂ) - 1)
  have hy : actualTensorL0 leechData hu y.val =
      weight • y.val := by
    simpa only [y, parityInclusion_val] using hCov j n u huGrade x (lam + spectatorEnergy d) hx
  let out := sectorOutput (i := i) (scale_ne_zero ha) hg he c (lcoeff ℂ dOut) r t hqOut ht y
  have hout : actualTensorL0 leechData hu out.val = (weight - spectatorEnergy dOut) • out.val :=
    sectorOutput_eigenvalue (i := i) (scale_ne_zero ha) hg he c dOut r t hqOut ht y weight hy
  have hshift : weight - spectatorEnergy dOut =
      lowestWeight leechData e + ((j + m - n - 1 : ℤ) : ℂ) := by
    rw [← hEnergy]
    dsimp only [weight, lam]
    push_cast
    ring
  have hresult := hout.trans (congrArg (fun w : ℂ => w • out.val) hshift)
  simpa only [projectedModes, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply,
    LinearMap.comp_apply, out, y, raw, x, input] using hresult

set_option maxHeartbeats 1000000 in
-- The two diagonal mode families use definitionally equal normalization proofs.
include hCov in
/-- The projected diagonal top current vanishes between complementary monomials
of equal energy and the same parity. -/
theorem projected_diagonal_top_current_of_equal_energy
    (hEnergy : spectatorEnergy d = spectatorEnergy dOut) (hI : MixedJacobi I) (w : G 0) :
    let y := topMode projectedBetween (oddGrade leechData i) G G (current i a) w
    (jEigenvalue e - 4 * localWeight e ^ 2 + localWeight e) • y = 0 ∧ y = 0 := by
  exact diagonal_top_current ha he
    (projectedBorcherds ha hg hg he he c (monomial d 1) z (lcoeff ℂ dOut) r
      t ht hk hqOut hsign hsign I hI)
    (projectedModes_shifts_of_equal_energy ha hg he c d z r t ht hk hsign I hCov
      dOut hqOut hEnergy) w

end EqualEnergy

include hCov in
/-- Projected covariance with the same complementary monomial on input and output. -/
theorem projectedModes_shifts : Shifts projected (oddGrade leechData i) G G :=
  projectedModes_shifts_of_equal_energy ha hg he c d z r t ht hk hsign I hCov d hq rfl

include hCov in
/-- The projected diagonal top obstruction with the same complementary monomial on both legs. -/
theorem projected_diagonal_top_current (hI : MixedJacobi I) (w : G 0) :
    let y := topMode projected (oddGrade leechData i) G G (current i a) w
    (jEigenvalue e - 4 * localWeight e ^ 2 + localWeight e) • y = 0 ∧ y = 0 :=
  projected_diagonal_top_current_of_equal_energy ha hg he c d z r t ht hk hsign I hCov
    d hq rfl hI w

end
end D5.S3.VertexAlgebra.LeechFrameRankOneJacobiRestriction
