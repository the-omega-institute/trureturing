/- GID: D5/S3/VertexAlgebra/Lattice/LeechFrame/LeechFrameRankOneJacobiRestriction/TwistedEnergy
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/Lattice/LeechFrame/LeechFrameRankOneJacobiRestriction/TwistedEnergy
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Actual twisted energy on a rank-one inclusion with a fixed spectator monomial. -/

import D5.S3.VertexAlgebra.Lattice.LeechFrame.LeechFrameRankOneJacobiRestriction.TwistedProjection
import D5.S3.VertexAlgebra.LatticeHalfFockGradedTrace
import D5.S3.VertexAlgebra.LatticeHalfFockChargedLZero

/-! The selected and complementary creation energies add under the actual twisted inclusion. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace D5.S3.VertexAlgebra.LeechFrameRankOneJacobiRestriction

noncomputable section

open ActualLeechHyperbolic (leechData)
open ActualLeechNormFourFrame (Index)
open ActualLeechHalfFockCurrents (orthonormalBasis)
open ActualLeechHalfFockTensorSplit
  (SinglePolynomial Complement ComplementPolynomial SplitPolynomial nativeSplit nativeTensorSplit)
open LatticeGeneratingFieldLocality (Oscillator)
open LatticeLightConeCoordinates (E lin)
open LeechFrameRankOneFieldTransport (embed spectator nativeSplit_embed_spectator)
open LatticeHalfFock (tensorL tensorEnd)
open LatticeHalfFockChargedCoefficients (omega)
open LatticeHalfFockChargedTensorCoefficients (ActualGround)
open LatticeHalfFockGradedTrace (actualTensorL0)
open LatticeHalfFockChargedLZero (L_zero_of_homogeneous_int)
open HalfFockSpectralFiberSource (actualInverse actualInverse_left actualInverse_right)
open MvPolynomial
open scoped BigOperators TensorProduct

/-- A creation label (k) contributes (2k+1) to twice the oscillator energy. -/
def creationWeight (k : ℕ) : ℤ := 2 * (k : ℤ) + 1

/-- Oscillator energy on a single selected polynomial, without the ground shift. -/
def singlePolynomialEnergy : Module.End ℂ SinglePolynomial :=
  (basisMonomials ℕ ℂ).constr ℂ fun d =>
    ((Finsupp.weight creationWeight d : ℂ) / 2) • monomial d 1

private theorem lin_weighted (k : ℕ) (u : E leechData) :
    IsWeightedHomogeneous (fun x => (omega leechData x : ℤ)) (lin k u) (creationWeight k) := by
  change IsWeightedHomogeneous _ (∑ j : Fin leechData.rank, u j • X (j, k)) _
  apply IsWeightedHomogeneous.sum
  intro j _
  apply (weightedHomogeneousSubmodule ℂ _ _).smul_mem
  change IsWeightedHomogeneous (fun x => (omega leechData x : ℤ)) (X (j, k)) (creationWeight k)
  simpa only [omega, creationWeight, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using
    (isWeightedHomogeneous_X (R := ℂ) (fun x => (omega leechData x : ℤ)) (j, k))

private theorem aeval_lin_monomial_weighted {σ : Type*} (label : σ → ℕ)
    (v : σ → E leechData) (d : σ →₀ ℕ) :
    IsWeightedHomogeneous (fun x => (omega leechData x : ℤ))
      (aeval (fun x => lin (label x) (v x)) (monomial d (1 : ℂ)) : Oscillator leechData)
      (Finsupp.weight (fun x => creationWeight (label x)) d) := by
  simp only [aeval_monomial, map_one, one_mul, Finsupp.weight_apply, Finsupp.sum, Finsupp.prod]
  exact IsWeightedHomogeneous.prod d.support _ _ fun x _ =>
    (lin_weighted (label x) (v x)).pow (d x)

private theorem twistedInclusion_embed (c : Index) (hu : IsUnit leechData.G.det)
    (p : SinglePolynomial) (d : (Complement c × ℕ) →₀ ℕ) (z : ActualGround leechData hu) :
    twistedInclusion c hu (monomial d 1) z p =
      (embed (orthonormalBasis c) p * spectator c (monomial d 1)) ⊗ₜ[ℂ] z := by
  apply (nativeTensorSplit c hu).injective
  change nativeTensorSplit c hu ((nativeTensorSplit c hu).symm ((p ⊗ₜ[ℂ] monomial d 1) ⊗ₜ[ℂ] z)) =
    nativeTensorSplit c hu ((embed (orthonormalBasis c) p * spectator c (monomial d 1)) ⊗ₜ[ℂ] z)
  rw [LinearEquiv.apply_symm_apply]
  change _ = nativeSplit c (embed (orthonormalBasis c) p * spectator c (monomial d 1)) ⊗ₜ[ℂ] z
  rw [nativeSplit_embed_spectator]

/-- With a complementary monomial fixed, actual (L_0) is selected oscillator energy plus
the scalar contributions of the spectator and the twisted ground. -/
theorem actualTensorL0_twistedInclusion (c : Index) (hu : IsUnit leechData.G.det)
    (p : SinglePolynomial) (d : (Complement c × ℕ) →₀ ℕ) (z : ActualGround leechData hu) :
    actualTensorL0 leechData hu (twistedInclusion c hu (monomial d 1) z p) =
      twistedInclusion c hu (monomial d 1) z
        (singlePolynomialEnergy p +
          ((leechData.rank : ℂ) / 16 +
            (Finsupp.weight (fun x : Complement c × ℕ => creationWeight x.2) d : ℂ) / 2) • p) := by
  let J := twistedInclusion c hu (monomial d 1) z
  let shift : ℂ := (leechData.rank : ℂ) / 16 +
    (Finsupp.weight (fun x : Complement c × ℕ => creationWeight x.2) d : ℂ) / 2
  have h : (actualTensorL0 leechData hu).comp J =
      J.comp (singlePolynomialEnergy + shift • LinearMap.id) := by
    apply (basisMonomials ℕ ℂ).ext
    intro m
    have hs : singlePolynomialEnergy (monomial m 1) =
        ((Finsupp.weight creationWeight m : ℂ) / 2) • monomial m 1 :=
      (basisMonomials ℕ ℂ).constr_basis ℂ _ m
    have hselected := aeval_lin_monomial_weighted id (fun _ => orthonormalBasis c) m
    have hspectator := aeval_lin_monomial_weighted Prod.snd
      (fun x : Complement c × ℕ => orthonormalBasis x.1.val) d
    let P := embed (orthonormalBasis c) (monomial m 1) * spectator c (monomial d 1)
    have hP : IsWeightedHomogeneous (fun x => (omega leechData x : ℤ)) P
        (Finsupp.weight creationWeight m +
          Finsupp.weight (fun x : Complement c × ℕ => creationWeight x.2) d) :=
      hselected.mul hspectator
    have hL := L_zero_of_homogeneous_int leechData (actualInverse leechData)
      (actualInverse_left leechData hu) (actualInverse_right leechData hu) P _ hP
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.id_apply, coe_basisMonomials]
    rw [hs, ← add_smul, map_smul]
    have hJ : J (monomial m 1) = P ⊗ₜ[ℂ] z := twistedInclusion_embed c hu _ d z
    rw [hJ]
    simp only [actualTensorL0, tensorL, tensorEnd, TensorProduct.map_tmul, LinearMap.id_apply,
      hL, TensorProduct.smul_tmul']
    congr 1
    simp only [shift, Int.cast_add]
    ring
  simpa only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply]
    using LinearMap.congr_fun h p

/-- Extracting a complementary monomial coefficient carries actual L₀ to the selected
oscillator energy with that monomial's spectator shift and the twisted ground shift. -/
theorem twistedProjection_comp_actualTensorL0 (c : Index) (hu : IsUnit leechData.G.det)
    (d : (Complement c × ℕ) →₀ ℕ) (r : ActualGround leechData hu →ₗ[ℂ] ℂ) :
    (twistedProjection c hu (lcoeff ℂ d) r).comp (actualTensorL0 leechData hu) =
      (singlePolynomialEnergy +
        ((leechData.rank : ℂ) / 16 +
          (Finsupp.weight (fun x : Complement c × ℕ => creationWeight x.2) d : ℂ) / 2) •
          LinearMap.id).comp (twistedProjection c hu (lcoeff ℂ d) r) := by
  classical
  let shift (m : (Complement c × ℕ) →₀ ℕ) : ℂ := (leechData.rank : ℂ) / 16 +
    (Finsupp.weight (fun x : Complement c × ℕ => creationWeight x.2) m : ℂ) / 2
  let P := twistedProjection c hu (lcoeff ℂ d) r
  let A : Module.End ℂ SinglePolynomial := singlePolynomialEnergy + shift d • LinearMap.id
  let S := (nativeTensorSplit c hu).symm.toLinearMap
  let left := (P.comp (actualTensorL0 leechData hu)).comp S
  let right := (A.comp P).comp S
  have h : left = right := by
    apply TensorProduct.ext_threefold
    intro p s z
    let insert : ComplementPolynomial c →ₗ[ℂ] SplitPolynomial c ⊗[ℂ] ActualGround leechData hu :=
      ((TensorProduct.mk ℂ (SplitPolynomial c) (ActualGround leechData hu)).flip z).comp
        (TensorProduct.mk ℂ SinglePolynomial (ComplementPolynomial c) p)
    have hs : left.comp insert = right.comp insert := by
      apply (basisMonomials (Complement c × ℕ) ℂ).ext
      intro m
      change P (actualTensorL0 leechData hu (twistedInclusion c hu (monomial m 1) z p)) =
        A (P (twistedInclusion c hu (monomial m 1) z p))
      have hproj (v : SinglePolynomial) :
          P (twistedInclusion c hu (monomial m 1) z v) =
            (if m = d then (1 : ℂ) else 0) • (r z • v) := by
        change twistedProjection c hu (lcoeff ℂ d) r
            ((nativeTensorSplit c hu).symm ((v ⊗ₜ[ℂ] monomial m 1) ⊗ₜ[ℂ] z)) = _
        simpa only [lcoeff_apply, coeff_monomial] using
          twistedProjection_tmul c hu (lcoeff ℂ d) r v (monomial m 1) z
      rw [actualTensorL0_twistedInclusion, hproj, hproj]
      by_cases hm : m = d
      · subst m
        simp only [ite_eq_left rfl, one_smul, map_smul] <;> rfl
      · simp only [ite_eq_right hm, zero_smul, map_zero]
    exact LinearMap.congr_fun hs s
  apply LinearMap.ext
  intro x
  have hx := LinearMap.congr_fun h (nativeTensorSplit c hu x)
  simpa only [left, right, S, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply] using hx

/-- On a standard-coordinate ground line, actual L₀ adds the twisted ground weight
to the selected polynomial energy. -/
theorem actualTensorL0_standard (hu : IsUnit leechData.G.det)
    (i : Fin leechData.rank) (a : ℂ) (p : SinglePolynomial) (z : ActualGround leechData hu) :
    actualTensorL0 leechData hu
        (embed (LeechFrameRankOneFieldTransport.standard i a) p ⊗ₜ[ℂ] z) =
      embed (LeechFrameRankOneFieldTransport.standard i a)
        (singlePolynomialEnergy p + ((leechData.rank : ℂ) / 16) • p) ⊗ₜ[ℂ] z := by
  let u := LeechFrameRankOneFieldTransport.standard i a
  let J := ((TensorProduct.mk ℂ (Oscillator leechData) (ActualGround leechData hu)).flip z).comp
    (embed u).toLinearMap
  have h : (actualTensorL0 leechData hu).comp J =
      J.comp (singlePolynomialEnergy + ((leechData.rank : ℂ) / 16) • LinearMap.id) := by
    apply (basisMonomials ℕ ℂ).ext
    intro m
    have hs : singlePolynomialEnergy (monomial m 1) =
        ((Finsupp.weight creationWeight m : ℂ) / 2) • monomial m 1 :=
      (basisMonomials ℕ ℂ).constr_basis ℂ _ m
    have hw : IsWeightedHomogeneous (fun x => (omega leechData x : ℤ))
        (embed u (monomial m 1)) (Finsupp.weight creationWeight m) :=
      aeval_lin_monomial_weighted id (fun _ => u) m
    have hL := L_zero_of_homogeneous_int leechData (actualInverse leechData)
      (actualInverse_left leechData hu) (actualInverse_right leechData hu)
      (embed u (monomial m 1)) _ hw
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.id_apply, coe_basisMonomials]
    rw [hs, ← add_smul, map_smul, add_comm]
    change actualTensorL0 leechData hu (embed u (monomial m 1) ⊗ₜ[ℂ] z) = _
    rw [actualTensorL0, tensorL, tensorEnd, TensorProduct.map_tmul, LinearMap.id_apply, hL]
    exact TensorProduct.smul_tmul' _ _ _
  simpa only [J, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.id_apply, LinearMap.flip_apply, TensorProduct.mk_apply, AlgHom.coe_toLinearMap]
    using LinearMap.congr_fun h p

end
end D5.S3.VertexAlgebra.LeechFrameRankOneJacobiRestriction
