/- GID: D5/S3/VertexAlgebra/Lattice/LeechFrame/LeechFrameRankOneJacobiRestriction/TwistedProjection
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/Lattice/LeechFrame/LeechFrameRankOneJacobiRestriction/TwistedProjection
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Rank-one coefficient extraction from the actual Leech twisted module. -/

import D5.S3.VertexAlgebra.Lattice.LeechFrame.LeechFrameRankOneFieldTransport

set_option autoImplicit false

namespace D5.S3.VertexAlgebra.LeechFrameRankOneJacobiRestriction

noncomputable section

open ActualLeechHyperbolic (leechData)
open ActualLeechNormFourFrame (Index)
open ActualLeechHalfFockCurrents (orthonormalBasis)
open ActualLeechHalfFockTensorSplit
  (SinglePolynomial ComplementPolynomial SplitPolynomial nativeTensorSplit
    nativeTensorSplit_actualParity splitParity polynomialSign)
open ActualLeechHalfFockQuadraticTransport (onSingle)
open LatticeHalfFockChargedTensorCoefficients (ActualGround ActualTensor)
open LatticeHalfFockCorrectedField (correctedField)
open LatticeHalfFockParityT (actualParity)
open LeechFrameRankOneFieldTransport (embed source standard frame_standard_twisted_linear)
open scoped TensorProduct

variable (c : Index) (hu : IsUnit leechData.G.det)
  (q : ComplementPolynomial c →ₗ[ℂ] ℂ) (r : ActualGround leechData hu →ₗ[ℂ] ℂ)

private def contractTwisted :
    SplitPolynomial c ⊗[ℂ] ActualGround leechData hu →ₗ[ℂ] SinglePolynomial :=
  ((TensorProduct.rid ℂ SinglePolynomial).toLinearMap.comp
    (TensorProduct.map LinearMap.id q)).comp
    ((TensorProduct.rid ℂ (SplitPolynomial c)).toLinearMap.comp
      (TensorProduct.map LinearMap.id r))

private theorem contractTwisted_tmul (p : SinglePolynomial) (s : ComplementPolynomial c)
    (z : ActualGround leechData hu) :
    contractTwisted c hu q r ((p ⊗ₜ[ℂ] s) ⊗ₜ[ℂ] z) = q s • (r z • p) := by
  simp only [contractTwisted, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
    LinearEquiv.coe_toLinearMap, TensorProduct.rid_tmul, map_smul]
  exact smul_comm (r z) (q s) p

/-- Extract the selected polynomial by contracting the complementary and ground factors. -/
def twistedProjection : ActualTensor leechData hu →ₗ[ℂ] SinglePolynomial :=
  (contractTwisted c hu q r).comp (nativeTensorSplit c hu).toLinearMap

theorem twistedProjection_tmul (p : SinglePolynomial) (s : ComplementPolynomial c)
    (z : ActualGround leechData hu) :
    twistedProjection c hu q r ((nativeTensorSplit c hu).symm ((p ⊗ₜ[ℂ] s) ⊗ₜ[ℂ] z)) =
      q s • (r z • p) := by
  simp only [twistedProjection, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply, contractTwisted_tmul]

/-- Insert a selected polynomial with fixed complementary and ground factors. -/
def twistedInclusion (k : ComplementPolynomial c) (z : ActualGround leechData hu) :
    SinglePolynomial →ₗ[ℂ] ActualTensor leechData hu :=
  (nativeTensorSplit c hu).symm.toLinearMap.comp
    (((TensorProduct.mk ℂ (SplitPolynomial c) (ActualGround leechData hu)).flip z).comp
      ((TensorProduct.mk ℂ SinglePolynomial (ComplementPolynomial c)).flip k))

theorem twistedProjection_comp_twistedInclusion
    (k : ComplementPolynomial c) (z : ActualGround leechData hu)
    (hq : q k = 1) (hr : r z = 1) :
    (twistedProjection c hu q r).comp (twistedInclusion c hu k z) = LinearMap.id := by
  apply LinearMap.ext
  intro p
  change twistedProjection c hu q r
      ((nativeTensorSplit c hu).symm ((p ⊗ₜ[ℂ] k) ⊗ₜ[ℂ] z)) = p
  rw [twistedProjection_tmul, hq, hr, one_smul, one_smul]

theorem twistedInclusion_parity (k : ComplementPolynomial c) (z : ActualGround leechData hu)
    (p : SinglePolynomial) (s t : ℂ)
    (hk : polynomialSign _ k = t • k) (hp : polynomialSign ℕ p = s • p) :
    actualParity leechData hu (twistedInclusion c hu k z p) =
      (s * t) • twistedInclusion c hu k z p := by
  have h := LinearMap.congr_fun (nativeTensorSplit_actualParity c hu)
    ((p ⊗ₜ[ℂ] k) ⊗ₜ[ℂ] z)
  rw [LinearEquiv.conj_apply_apply] at h
  apply (nativeTensorSplit c hu).injective
  change nativeTensorSplit c hu (actualParity leechData hu
      ((nativeTensorSplit c hu).symm ((p ⊗ₜ[ℂ] k) ⊗ₜ[ℂ] z))) =
    nativeTensorSplit c hu ((s * t) • (nativeTensorSplit c hu).symm ((p ⊗ₜ[ℂ] k) ⊗ₜ[ℂ] z))
  rw [h, map_smul, LinearEquiv.apply_symm_apply]
  simp only [splitParity, TensorProduct.map_tmul, LinearMap.id_apply, AlgHom.coe_toLinearMap,
    hk, hp, TensorProduct.smul_tmul_smul, TensorProduct.smul_tmul']

theorem twistedInclusion_coefficient (k : ComplementPolynomial c)
    (z : ActualGround leechData hu) (A : Module.End ℂ SinglePolynomial)
    (F : Module.End ℂ (ActualTensor leechData hu))
    (hF : (nativeTensorSplit c hu).conj F = onSingle c hu A) (p : SinglePolynomial) :
    F (twistedInclusion c hu k z p) = twistedInclusion c hu k z (A p) := by
  have h := LinearMap.congr_fun hF ((p ⊗ₜ[ℂ] k) ⊗ₜ[ℂ] z)
  rw [LinearEquiv.conj_apply_apply] at h
  apply (nativeTensorSplit c hu).injective
  change nativeTensorSplit c hu (F ((nativeTensorSplit c hu).symm ((p ⊗ₜ[ℂ] k) ⊗ₜ[ℂ] z))) =
    nativeTensorSplit c hu ((nativeTensorSplit c hu).symm ((A p ⊗ₜ[ℂ] k) ⊗ₜ[ℂ] z))
  rw [h, LinearEquiv.apply_symm_apply]
  simp only [onSingle, TensorProduct.map_tmul, LinearMap.id_apply]

/-- A complementary parity eigenfunctional contributes its eigenvalue to the contraction. -/
theorem twistedProjection_parity (t : ℂ)
    (hq : ∀ s, q (polynomialSign _ s) = t * q s) (x : ActualTensor leechData hu) :
    twistedProjection c hu q r (actualParity leechData hu x) =
      t • polynomialSign ℕ (twistedProjection c hu q r x) := by
  have hcontract :
      (contractTwisted c hu q r).comp (TensorProduct.map (splitParity c) LinearMap.id) =
        t • ((polynomialSign ℕ).toLinearMap.comp (contractTwisted c hu q r)) := by
    apply TensorProduct.ext_threefold
    intro p s z
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, splitParity, TensorProduct.map_tmul,
      LinearMap.id_apply, AlgHom.coe_toLinearMap, contractTwisted_tmul, hq, map_smul,
      smul_smul, mul_assoc]
  have hx := LinearMap.congr_fun (nativeTensorSplit_actualParity c hu) (nativeTensorSplit c hu x)
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply] at hx
  exact (congrArg (contractTwisted c hu q r) hx).trans
    (LinearMap.congr_fun hcontract (nativeTensorSplit c hu x))

/-- The extracted polynomial has the product of the complementary and total parities. -/
theorem twistedProjection_parity_of_eigen (t s : ℂ)
    (hq : ∀ v, q (polynomialSign _ v) = t * q v) (ht : t * t = 1)
    (x : ActualTensor leechData hu) (hx : actualParity leechData hu x = s • x) :
    polynomialSign ℕ (twistedProjection c hu q r x) =
      (t * s) • twistedProjection c hu q r x := by
  have h := twistedProjection_parity c hu q r t hq x
  rw [hx, map_smul] at h
  simpa only [smul_smul, ht, one_smul] using
    (congrArg (fun p : SinglePolynomial => t • p) h).symm

/-- The projected frame coefficient on the full twisted module and the normalized
standard-coordinate coefficient on every ground line use the same endomorphism. -/
theorem twistedProjection_coefficient (i : Fin leechData.rank) (a : ℂ)
    (ha : a^2 * (leechData.G i i : ℂ) = 1) (z₀ : ActualGround leechData hu) (hz₀ : z₀ ≠ 0)
    (p : SinglePolynomial) (e : ℤ) :
    ∃ A : Module.End ℂ SinglePolynomial,
      (twistedProjection c hu q r).comp
          ((correctedField leechData hu (source (orthonormalBasis c) p)).coeff e) =
        A.comp (twistedProjection c hu q r) ∧
      ∀ (z : ActualGround leechData hu) (v : SinglePolynomial),
        (correctedField leechData hu (source (standard i a) p)).coeff e
          (embed (standard i a) v ⊗ₜ[ℂ] z) = embed (standard i a) (A v) ⊗ₜ[ℂ] z := by
  obtain ⟨A, hframe, hstandard⟩ := frame_standard_twisted_linear hu c i a ha z₀ hz₀ p e
  refine ⟨A, ?_, hstandard⟩
  have hcontract : (contractTwisted c hu q r).comp (onSingle c hu A) =
      A.comp (contractTwisted c hu q r) := by
    apply TensorProduct.ext_threefold
    intro v s z
    simp only [LinearMap.comp_apply, onSingle, TensorProduct.map_tmul, LinearMap.id_apply,
      contractTwisted_tmul, map_smul]
  apply LinearMap.ext
  intro x
  have hx := LinearMap.congr_fun hframe (nativeTensorSplit c hu x)
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply] at hx
  exact (congrArg (contractTwisted c hu q r) hx).trans
    (LinearMap.congr_fun hcontract (nativeTensorSplit c hu x))

end
end D5.S3.VertexAlgebra.LeechFrameRankOneJacobiRestriction

#print axioms D5.S3.VertexAlgebra.LeechFrameRankOneJacobiRestriction.twistedProjection_coefficient
