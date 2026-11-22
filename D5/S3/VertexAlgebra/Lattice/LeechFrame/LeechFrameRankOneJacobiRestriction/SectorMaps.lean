/- GID: D5/S3/VertexAlgebra/Lattice/LeechFrame/LeechFrameRankOneJacobiRestriction/SectorMaps
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/Lattice/LeechFrame/LeechFrameRankOneJacobiRestriction/SectorMaps
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Input and output maps for the literal rank-one twisted sector. -/

import D5.S3.VertexAlgebra.Lattice.LeechFrame.LeechFrameRankOneJacobiRestriction.SectorCoordinates
import D5.S3.VertexAlgebra.Lattice.LeechFrame.LeechFrameRankOneJacobiRestriction.OddSource

/-! Fixed-source mode compatibility for the two maps between the rank-one sector and the frame. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace D5.S3.VertexAlgebra.LeechFrameRankOneJacobiRestriction

noncomputable section

open ActualLeechHyperbolic (leechData)
open ActualLeechNormFourFrame (Index)
open ActualLeechHalfFockCurrents (orthonormalBasis)
open ActualLeechHalfFockTensorSplit (SinglePolynomial ComplementPolynomial polynomialSign)
open LatticeHalfFockChargedTensorCoefficients (ActualGround)
open LatticeHalfFockCorrectedField (correctedField)
open LatticeHalfFockParityT (actualParity)
open HalfFock.LatticeHalfFockParityField (paritySpace fixedParitySlice)
open LeechFrameRankOneFieldTransport (embed source standard standard_embed
  frame_standard_twisted_linear)
open RankOneTwistedParity (coordinate put_injective evenHeisenberg polynomialParity)
open RankOneTwistedTopDetection (Sector paritySign sectorModes sectorModes_val)
open scoped TensorProduct VertexOperator

open private sourcePolynomial source_cover from
  D5.S3.VertexAlgebra.Lattice.LeechFrame.LeechFrameRankOneJacobiRestriction.OddSource
open private even_coordinate from D5.S3.VertexAlgebra.Modules.RankOne.RankOneSource
open private fixedSlice_val from D5.S3.VertexAlgebra.Modules.RankOne.RankOneTwistedTopDetection

variable {hu : IsUnit leechData.G.det} {i : Fin leechData.rank} {a : ℂ}
  {g : ActualGround leechData hu} {e : ℕ}
  (ha : a ≠ 0) (hg : g ≠ 0) (he : e < 2)

local notation "C" => sectorCoordinates leechData hu i a ha g hg e

/-- Insert the sector polynomial into the selected frame factor. -/
def sectorInput (c : Index) (k : ComplementPolynomial c) (z : ActualGround leechData hu)
    (t : ℂ) (hk : polynomialSign _ k = t • k) :
    Sector leechData hu i a g e →ₗ[ℂ] paritySpace leechData hu (paritySign e * t) :=
  ((twistedInclusion c hu k z).comp
    ((polynomialParity e).subtype.comp (C).symm.toLinearMap)).codRestrict _
    (fun v => by
      simp only [paritySpace, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.id_apply, sub_eq_zero, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        Submodule.subtype_apply]
      exact twistedInclusion_parity c hu k z ((C).symm v).val (paritySign e) t hk
        ((mem_polynomialParity_iff_polynomialSign he _).mp ((C).symm v).property))

/-- Contract any vector in the full ambient parity space and return it to the literal sector. -/
def sectorOutput (c : Index) (q : ComplementPolynomial c →ₗ[ℂ] ℂ)
    (r : ActualGround leechData hu →ₗ[ℂ] ℂ) (t : ℂ)
    (hq : ∀ v, q (polynomialSign _ v) = t * q v) (ht : t * t = 1) :
    paritySpace leechData hu (paritySign e * t) →ₗ[ℂ] Sector leechData hu i a g e :=
  (C).toLinearMap.comp
    (((twistedProjection c hu q r).comp
      (paritySpace leechData hu (paritySign e * t)).subtype).codRestrict (polynomialParity e)
      fun x => by
        have hx := x.property
        simp only [paritySpace, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
          LinearMap.id_apply, sub_eq_zero] at hx
        apply (mem_polynomialParity_iff_polynomialSign he _).mpr
        have h := twistedProjection_parity_of_eigen c hu q r t (paritySign e * t) hq ht x.val hx
        rw [mul_left_comm t (paritySign e), ht, mul_one] at h
        exact h)

private theorem sectorModes_coordinates (hn : a * (a * (leechData.G i i : ℂ)) = 1)
    (n : ℤ) (u : evenHeisenberg leechData i) (A : Module.End ℂ SinglePolynomial)
    (hA : ∀ p : SinglePolynomial,
      (correctedField leechData hu u.val).coeff (2 * (-n - 1))
        (embed (standard i a) p ⊗ₜ[ℂ] g) = embed (standard i a) (A p) ⊗ₜ[ℂ] g)
    (v : Sector leechData hu i a g e) :
    ((C).symm (sectorModes hn he n u v)).val = A ((C).symm v).val := by
  have hval (w : Sector leechData hu i a g e) :
      w.val = embed (standard i a) ((C).symm w).val ⊗ₜ[ℂ] g := by
    simpa only [LinearEquiv.apply_symm_apply] using
      sectorCoordinates_val leechData hu i a ha g hg e ((C).symm w)
  have h := (hval (sectorModes hn he n u v)).symm
  rw [sectorModes_val, hval v, hA] at h
  apply put_injective leechData hu i a ha g hg
  change coordinate leechData i a ((C).symm (sectorModes hn he n u v)).val ⊗ₜ[ℂ] g =
    coordinate leechData i a (A ((C).symm v).val) ⊗ₜ[ℂ] g
  simpa only [standard_embed, coordinate] using h

/-- The input map intertwines the literal sector action and the actual frame action. -/
theorem sectorInput_mode (c : Index) (k : ComplementPolynomial c) (z : ActualGround leechData hu)
    (t : ℂ) (hk : polynomialSign _ k = t • k)
    (hn : a * (a * (leechData.G i i : ℂ)) = 1)
    (n : ℤ) (u : evenHeisenberg leechData i) (v : Sector leechData hu i a g e) :
    let hnorm : a^2 * (leechData.G i i : ℂ) = 1 := by simpa only [pow_two, mul_assoc] using hn
    sectorInput ha hg he c k z t hk (sectorModes hn he n u v) =
      ((fixedParitySlice leechData hu (paritySign e * t) (fixedSource hnorm c u))[[n]])
        (sectorInput ha hg he c k z t hk v) := by
  intro hnorm
  let p := sourcePolynomial a u.val
  have hp : source (standard i a) p = u.val := source_cover hnorm (even_coordinate u.property)
  obtain ⟨A, hframe, hstandard⟩ :=
    frame_standard_twisted_linear hu c i a hnorm g hg p (2 * (-n - 1))
  have hmode := sectorModes_coordinates ha hg he hn n u A (by
    rw [← hp]
    exact hstandard g) v
  apply Subtype.ext
  rw [fixedSlice_val]
  change twistedInclusion c hu k z ((C).symm (sectorModes hn he n u v)).val =
    (correctedField leechData hu (source (orthonormalBasis c) p)).coeff (2 * (-n - 1))
      (twistedInclusion c hu k z ((C).symm v).val)
  rw [hmode, twistedInclusion_coefficient c hu k z A _ hframe]

/-- The output map intertwines the frame action on the full ambient parity space. -/
theorem sectorOutput_mode (c : Index) (q : ComplementPolynomial c →ₗ[ℂ] ℂ)
    (r : ActualGround leechData hu →ₗ[ℂ] ℂ) (t : ℂ)
    (hq : ∀ v, q (polynomialSign _ v) = t * q v) (ht : t * t = 1)
    (hn : a * (a * (leechData.G i i : ℂ)) = 1) (n : ℤ)
    (u : evenHeisenberg leechData i) (x : paritySpace leechData hu (paritySign e * t)) :
    let hnorm : a^2 * (leechData.G i i : ℂ) = 1 := by simpa only [pow_two, mul_assoc] using hn
    sectorOutput ha hg he c q r t hq ht
        (((fixedParitySlice leechData hu (paritySign e * t) (fixedSource hnorm c u))[[n]]) x) =
      sectorModes hn he n u (sectorOutput ha hg he c q r t hq ht x) := by
  intro hnorm
  let p := sourcePolynomial a u.val
  have hp : source (standard i a) p = u.val := source_cover hnorm (even_coordinate u.property)
  obtain ⟨A, hframe, hstandard⟩ :=
    twistedProjection_coefficient c hu q r i a hnorm g hg p (2 * (-n - 1))
  have hmode := sectorModes_coordinates ha hg he hn n u A (by
    rw [← hp]
    exact hstandard g) (sectorOutput ha hg he c q r t hq ht x)
  apply (C).symm.injective
  apply Subtype.ext
  rw [hmode]
  simp only [sectorOutput, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply, LinearMap.codRestrict_apply, Submodule.subtype_apply,
    fixedSlice_val]
  exact LinearMap.congr_fun hframe x.val

end
end D5.S3.VertexAlgebra.LeechFrameRankOneJacobiRestriction
