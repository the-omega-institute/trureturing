/- GID: D5/S3/VertexAlgebra/Lattice/LeechFrame/LeechFrameRankOneJacobiRestriction/SectorEnergy
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/Lattice/LeechFrame/LeechFrameRankOneJacobiRestriction/SectorEnergy
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact L₀ eigenvalue transport under the literal-sector input and output maps. -/

import D5.S3.VertexAlgebra.Lattice.LeechFrame.LeechFrameRankOneJacobiRestriction.TwistedEnergy
import D5.S3.VertexAlgebra.Lattice.LeechFrame.LeechFrameRankOneJacobiRestriction.SectorMaps

/-! A fixed complementary monomial contributes the same shift to inclusion and contraction. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace D5.S3.VertexAlgebra.LeechFrameRankOneJacobiRestriction

noncomputable section

open ActualLeechHyperbolic (leechData)
open ActualLeechNormFourFrame (Index)
open ActualLeechHalfFockTensorSplit (Complement SinglePolynomial polynomialSign)
open HalfFock.LatticeHalfFockParityField (paritySpace)
open LatticeHalfFockChargedTensorCoefficients (ActualGround)
open LatticeHalfFockGradedTrace (actualTensorL0)
open LeechFrameRankOneFieldTransport (embed standard standard_embed)
open RankOneTwistedParity (coordinate put put_injective)
open RankOneTwistedTopDetection (Sector paritySign)
open MvPolynomial (monomial lcoeff)
open scoped TensorProduct

/-- Oscillator energy of the fixed complementary monomial. -/
def spectatorEnergy {c : Index} (d : (Complement c × ℕ) →₀ ℕ) : ℂ :=
  (Finsupp.weight (fun x : Complement c × ℕ => creationWeight x.2) d : ℂ) / 2

variable {hu : IsUnit leechData.G.det} {i : Fin leechData.rank} {a : ℂ}
  {g : ActualGround leechData hu} {e : ℕ}
  (ha : a ≠ 0) (hg : g ≠ 0) (he : e < 2)

local notation "C" => sectorCoordinates leechData hu i a ha g hg e
local notation "groundWeight" => ((leechData.rank : ℂ) / 16)

private theorem standard_eigen_iff (v : Sector leechData hu i a g e) (lam : ℂ) :
    actualTensorL0 leechData hu v.val = lam • v.val ↔
      singlePolynomialEnergy ((C).symm v).val + groundWeight • ((C).symm v).val =
        lam • ((C).symm v).val := by
  have hval : v.val = embed (standard i a) ((C).symm v).val ⊗ₜ[ℂ] g := by
    simpa only [LinearEquiv.apply_symm_apply] using
      sectorCoordinates_val leechData hu i a ha g hg e ((C).symm v)
  have hput (p : SinglePolynomial) :
      put leechData hu i a g p = embed (standard i a) p ⊗ₜ[ℂ] g := by
    change coordinate leechData i a p ⊗ₜ[ℂ] g = embed (standard i a) p ⊗ₜ[ℂ] g
    rw [coordinate, standard_embed]
  rw [hval, actualTensorL0_standard, ← hput, ← hput, ← map_smul]
  exact (put_injective leechData hu i a ha g hg).eq_iff

/-- Including a literal-sector eigenvector adds the spectator's oscillator energy. -/
theorem sectorInput_eigenvalue (c : Index) (d : (Complement c × ℕ) →₀ ℕ)
    (z : ActualGround leechData hu) (t : ℂ)
    (hk : polynomialSign _ (monomial d 1) = t • monomial d 1)
    (v : Sector leechData hu i a g e) (lam : ℂ)
    (hv : actualTensorL0 leechData hu v.val = lam • v.val) :
    let y := sectorInput ha hg he c (monomial d 1) z t hk v
    actualTensorL0 leechData hu y.val = (lam + spectatorEnergy d) • y.val := by
  let p := ((C).symm v).val
  have hp : singlePolynomialEnergy p + groundWeight • p = lam • p :=
    (standard_eigen_iff ha hg v lam).mp hv
  change actualTensorL0 leechData hu (twistedInclusion c hu (monomial d 1) z p) =
    (lam + spectatorEnergy d) • twistedInclusion c hu (monomial d 1) z p
  rw [actualTensorL0_twistedInclusion]
  change twistedInclusion c hu (monomial d 1) z
      (singlePolynomialEnergy p + (groundWeight + spectatorEnergy d) • p) = _
  rw [add_smul, ← add_assoc, hp, ← add_smul, map_smul]

/-- Contracting a full ambient parity vector subtracts the spectator energy from its L₀
eigenvalue. The resulting eigenvalue equation also holds when the contraction vanishes. -/
theorem sectorOutput_eigenvalue (c : Index) (d : (Complement c × ℕ) →₀ ℕ)
    (r : ActualGround leechData hu →ₗ[ℂ] ℂ) (t : ℂ)
    (hq : ∀ v, lcoeff ℂ d (polynomialSign _ v) = t * lcoeff ℂ d v) (ht : t * t = 1)
    (x : paritySpace leechData hu (paritySign e * t)) (lam : ℂ)
    (hx : actualTensorL0 leechData hu x.val = lam • x.val) :
    let y := sectorOutput (i := i) ha hg he c (lcoeff ℂ d) r t hq ht x
    actualTensorL0 leechData hu y.val = (lam - spectatorEnergy d) • y.val := by
  let y := sectorOutput (i := i) ha hg he c (lcoeff ℂ d) r t hq ht x
  let P := twistedProjection c hu (lcoeff ℂ d) r
  have hy : ((C).symm y).val = P x.val := by
    simp only [y, P, sectorOutput, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply, LinearMap.codRestrict_apply, Submodule.subtype_apply]
  have hP := LinearMap.congr_fun (twistedProjection_comp_actualTensorL0 c hu d r) x.val
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.id_apply, hx, map_smul] at hP
  change lam • P x.val =
    singlePolynomialEnergy (P x.val) + (groundWeight + spectatorEnergy d) • P x.val at hP
  change actualTensorL0 leechData hu y.val = (lam - spectatorEnergy d) • y.val
  apply (standard_eigen_iff ha hg y _).mpr
  rw [hy, sub_smul]
  exact eq_sub_iff_add_eq.mpr (by simpa only [add_smul, add_assoc] using hP.symm)

end
end D5.S3.VertexAlgebra.LeechFrameRankOneJacobiRestriction
