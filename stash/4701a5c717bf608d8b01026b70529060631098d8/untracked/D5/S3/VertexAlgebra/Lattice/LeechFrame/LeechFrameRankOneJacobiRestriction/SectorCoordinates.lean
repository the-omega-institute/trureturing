/- GID: D5/S3/VertexAlgebra/Lattice/LeechFrame/LeechFrameRankOneJacobiRestriction/SectorCoordinates
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/Lattice/LeechFrame/LeechFrameRankOneJacobiRestriction/SectorCoordinates
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Polynomial parity and linear coordinates on the actual rank-one twisted sector. -/

import D5.S3.VertexAlgebra.Lattice.LeechFrame.LeechFrameRankOneJacobiRestriction.TwistedProjection
import D5.S3.VertexAlgebra.Modules.RankOne.RankOneTwistedTopDetection

/-! Polynomial coordinates on the standard rank-one twisted sector. -/

set_option autoImplicit false

namespace D5.S3.VertexAlgebra.LeechFrameRankOneJacobiRestriction

noncomputable section

open ActualLeechHalfFockTensorSplit (polynomialSign)
open LatticeGeneratingFieldLocality (LatticeData Oscillator)
open LatticeHalfFockChargedTensorCoefficients (ActualGround)
open LeechFrameRankOneFieldTransport (embed standard standard_embed)
open RankOneTwistedParity (Fock coordinate put put_injective polynomialParity)
open RankOneTwistedTopDetection (Sector paritySign)
open MvPolynomial
open scoped BigOperators TensorProduct

private theorem polynomialSign_monomial (d : ℕ →₀ ℕ) :
    polynomialSign ℕ (monomial d (1 : ℂ)) = (-1 : ℂ) ^ d.degree • monomial d 1 := by
  calc
    _ = ∏ n ∈ d.support, (-X n : Fock) ^ d n := by
      simp only [polynomialSign, aeval_monomial, map_one, one_mul, Finsupp.prod]
    _ = (-1 : Fock) ^ d.degree * monomial d 1 := by
      simp only [neg_pow (X _ : Fock), Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
        Finsupp.degree_apply, monic_monomial_eq, Finsupp.prod]
    _ = _ := by simp only [Algebra.smul_def, map_pow, map_neg, map_one]

private theorem coeff_polynomialSign (p : Fock) (d : ℕ →₀ ℕ) :
    (polynomialSign ℕ p).coeff d = (-1 : ℂ) ^ d.degree * p.coeff d := by
  classical
  have h : (lcoeff ℂ d).comp (polynomialSign ℕ).toLinearMap =
      (-1 : ℂ) ^ d.degree • lcoeff ℂ d := by
    apply (basisMonomials ℕ ℂ).ext
    intro m
    change (polynomialSign ℕ (monomial m (1 : ℂ))).coeff d =
      (-1 : ℂ) ^ d.degree * (monomial m (1 : ℂ)).coeff d
    rw [polynomialSign_monomial, coeff_smul, smul_eq_mul]
    by_cases hm : m = d
    · subst m
      rfl
    · simp [coeff_monomial, hm]
  exact LinearMap.congr_fun h p

/-- For the two sector parities, coefficient support is equivalent to the sign eigenvalue. -/
theorem mem_polynomialParity_iff_polynomialSign {e : ℕ} (he : e < 2) (p : Fock) :
    p ∈ polynomialParity e ↔ polynomialSign ℕ p = paritySign e • p := by
  change (∀ d : ℕ →₀ ℕ, d.degree % 2 ≠ e → p.coeff d = 0) ↔ _
  constructor
  · intro hp
    apply MvPolynomial.ext
    intro d
    rw [coeff_polynomialSign, coeff_smul, smul_eq_mul, paritySign,
      neg_one_pow_eq_pow_mod_two d.degree]
    by_cases hd : d.degree % 2 = e
    · rw [hd]
    · rw [hp d hd, mul_zero, mul_zero]
  · intro hp d hd
    by_contra hzero
    have h := congrArg (fun v : Fock => v.coeff d) hp
    rw [coeff_polynomialSign, coeff_smul, smul_eq_mul, paritySign,
      neg_one_pow_eq_pow_mod_two d.degree] at h
    have hsign := mul_right_cancel₀ hzero h
    have hbits : (d.degree % 2 = 0 ∧ e = 1) ∨ (d.degree % 2 = 1 ∧ e = 0) := by omega
    rcases hbits with ⟨hd', he'⟩ | ⟨hd', he'⟩ <;> norm_num [hd', he'] at hsign

/-- Identify the polynomial parity submodule with the literal sector on the fixed ground line. -/
def sectorCoordinates (D : LatticeData) (hu : IsUnit D.G.det) (i : Fin D.rank) (a : ℂ)
    (ha : a ≠ 0) (g : ActualGround D hu) (hg : g ≠ 0) (e : ℕ) :
    polynomialParity e ≃ₗ[ℂ] Sector D hu i a g e :=
  Submodule.equivMapOfInjective (put D hu i a g) (put_injective D hu i a ha g hg)
    (polynomialParity e)

theorem sectorCoordinates_val (D : LatticeData) (hu : IsUnit D.G.det)
    (i : Fin D.rank) (a : ℂ) (ha : a ≠ 0) (g : ActualGround D hu) (hg : g ≠ 0)
    (e : ℕ) (p : polynomialParity e) :
    (sectorCoordinates D hu i a ha g hg e p).val =
      embed (standard i a) p.val ⊗ₜ[ℂ] g := by
  have h : coordinate D i a = embed (standard i a) := by
    apply MvPolynomial.algHom_ext
    intro n
    simp only [standard_embed, coordinate, aeval_X]
  change coordinate D i a p.val ⊗ₜ[ℂ] g = embed (standard i a) p.val ⊗ₜ[ℂ] g
  rw [h]

end
end D5.S3.VertexAlgebra.LeechFrameRankOneJacobiRestriction
