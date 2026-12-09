/- GID: D5/S3/LinearAlgebra/Matrix/RealSkewSpectralBounds
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/Matrix/RealSkewSpectralBounds
   mirror-E: none(waiver:kernel-checked-matrix-proof)
   anchors: []
   utility: none
   digest: Rank parity and the Hermitian spectral theorem give real skew contraction trace and rank bounds. -/

import D5.S3.QuadraticForms.RadicalQuotientIsometry
import D5.S3.QuadraticForms.SymplecticBasis
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Order.Star.Real

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix Unitary
open D5.S3.QuadraticForms.RadicalQuotientIsometry (reduced reduced_nondegenerate)
open D5.S3.QuadraticForms.SymplecticBasis (exists_isSymplecticBasis)

namespace D5.S3.LinearAlgebra.Matrix.RealSkewSpectralBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem skew_bilin_apply (K : Matrix ι ι ℝ) (hs : Kᵀ = -K) (x y : ι → ℝ) :
    K.toBilin' x y = -(y ⬝ᵥ (K *ᵥ x)) := by
  rw [Matrix.toBilin'_apply', ← dotProduct_transpose_mulVec K y x, hs, Matrix.neg_mulVec,
    dotProduct_neg]

private theorem toBilin'_ker_eq_mulVecLin_ker (K : Matrix ι ι ℝ) (hs : Kᵀ = -K) :
    K.toBilin'.ker = K.mulVecLin.ker := by
  ext x
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · intro hz
    funext i
    have hi := LinearMap.congr_fun hz (Pi.single i (1 : ℝ))
    rw [skew_bilin_apply K hs, single_dotProduct] at hi
    simpa using hi
  · intro hz
    ext y
    simp [skew_bilin_apply K hs, hz]

/-- The matrix rank of a real skew-symmetric matrix is even. -/
private theorem even_rank_of_skew (K : Matrix ι ι ℝ) (hs : Kᵀ = -K) : Even K.rank := by
  let B := K.toBilin'
  have hB : B.IsAlt := by
    intro x
    have h := skew_bilin_apply K hs x x
    rw [← Matrix.toBilin'_apply'] at h
    change B x x = 0
    change B x x = -B x x at h
    linarith
  have hAlt : (reduced B hB.isRefl).IsAlt := by
    intro v
    induction v using Submodule.Quotient.induction_on with
    | _ x => exact hB.self_eq_zero x
  obtain ⟨k, basis, _⟩ := exists_isSymplecticBasis hAlt (reduced_nondegenerate B hB.isRefl)
  have hdim := Module.finrank_eq_card_basis basis
  have hrank : K.rank = Module.finrank ℝ ((ι → ℝ) ⧸ B.ker) := by
    change _ = Module.finrank ℝ ((ι → ℝ) ⧸ K.toBilin'.ker)
    rw [toBilin'_ker_eq_mulVecLin_ker K hs, Matrix.rank]
    exact K.mulVecLin.quotKerEquivRange.finrank_eq.symm
  rw [hrank, hdim]
  simp

omit [DecidableEq ι] in
private theorem rank_add_nullity (K : Matrix ι ι ℝ) :
    K.rank + Module.finrank ℝ K.mulVecLin.ker = Fintype.card ι := by
  simpa only [Matrix.rank, Module.finrank_fintype_fun_eq_card] using
    K.mulVecLin.finrank_range_add_finrank_ker

/-- A real skew-symmetric matrix of odd order is singular. -/
theorem det_skew_odd (K : Matrix ι ι ℝ) (hskew : Kᵀ = -K)
    (hodd : Odd (Fintype.card ι)) : K.det = 0 := by
  by_contra hdet
  have hfull := Matrix.rank_of_det_ne_zero (A := K) hdet
  obtain ⟨k, hk⟩ := even_rank_of_skew K hskew
  obtain ⟨m, hm⟩ := hodd
  omega

/-- A real skew-symmetric matrix of odd order has a nonzero kernel. -/
private theorem one_le_nullity_of_odd_skew (K : Matrix ι ι ℝ) (hs : Kᵀ = -K)
    (hodd : Odd (Fintype.card ι)) : 1 ≤ Module.finrank ℝ K.mulVecLin.ker := by
  obtain ⟨k, hk⟩ := even_rank_of_skew K hs
  obtain ⟨m, hm⟩ := hodd
  have h := rank_add_nullity K
  omega

/-- A singular real skew-symmetric matrix of even order has at least two
kernel dimensions. -/
private theorem two_le_nullity_of_even_singular_skew (K : Matrix ι ι ℝ) (hs : Kᵀ = -K)
    (heven : Even (Fintype.card ι)) (hdet : K.det = 0) :
    2 ≤ Module.finrank ℝ K.mulVecLin.ker := by
  have hne : K.mulVecLin.ker ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective K.mulVec := LinearMap.ker_eq_bot.mp hbot
    exact (K.isUnit_iff_isUnit_det.mp (Matrix.mulVec_injective_iff_isUnit.mp hinj)).ne_zero hdet
  have hnull : Module.finrank ℝ K.mulVecLin.ker ≠ 0 :=
    fun hzero => hne (Submodule.finrank_eq_zero.mp hzero)
  obtain ⟨k, hk⟩ := even_rank_of_skew K hs
  obtain ⟨m, hm⟩ := heven
  have h := rank_add_nullity K
  omega

/-- The trace of a Hermitian matrix below the identity is bounded by its rank. -/
theorem trace_le_rank_of_complement_posSemidef (A : Matrix ι ι ℝ)
    (h : ((1 : Matrix ι ι ℝ) - A).PosSemidef) : A.trace ≤ A.rank := by
  have hA : A.IsHermitian := by
    have hs := h.isHermitian.eq
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one] at hs
    change Aᴴ = A
    calc
      Aᴴ = 1 - (1 - Aᴴ) := by abel
      _ = 1 - (1 - A) := congrArg (fun X : Matrix ι ι ℝ => 1 - X) hs
      _ = A := by abel
  let u := star hA.eigenvectorUnitary
  let U := Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) u
  have hU : (U ((1 : Matrix ι ι ℝ) - A)).PosSemidef := by
    change (((↑u : Matrix ι ι ℝ) * ((1 : Matrix ι ι ℝ) - A)) * star (↑u : Matrix ι ι ℝ)).PosSemidef
    exact h.mul_mul_conjTranspose_same (↑u : Matrix ι ι ℝ)
  have hdiag : U A = Matrix.diagonal hA.eigenvalues := by
    simpa only [U, u, RCLike.ofReal_real_eq_id, Function.id_comp] using
      hA.conjStarAlgAut_star_eigenvectorUnitary
  rw [map_sub, map_one, hdiag, ← Matrix.diagonal_one, Matrix.diagonal_sub,
    Matrix.posSemidef_diagonal_iff] at hU
  have htop (i : ι) : hA.eigenvalues i ≤ 1 := sub_nonneg.mp (hU i)
  rw [hA.trace_eq_sum_eigenvalues, hA.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  calc
    _ ≤ ∑ i : ι, if hA.eigenvalues i ≠ 0 then (1 : ℝ) else 0 := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : hA.eigenvalues i = 0
      · simp [hi]
      · rw [ite_eq_left hi]
        exact htop i
    _ = _ := by
      rw [← Finset.sum_filter]
      simp

private theorem kernel_dim_le_frobenius_deficit (K : Matrix ι ι ℝ)
    (hcontract : ((1 : Matrix ι ι ℝ) - Kᵀ * K).PosSemidef) :
    (Module.finrank ℝ K.mulVecLin.ker : ℝ) ≤
      (Fintype.card ι : ℝ) - (Kᵀ * K).trace := by
  have h := trace_le_rank_of_complement_posSemidef (Kᵀ * K) hcontract
  rw [Matrix.rank_transpose_mul_self] at h
  have hdim : (K.rank : ℝ) + (Module.finrank ℝ K.mulVecLin.ker : ℝ) =
      (Fintype.card ι : ℝ) := by
    exact_mod_cast rank_add_nullity K
  linarith only [h, hdim]

/-- A real skew contraction loses at least one unit of squared Frobenius
norm in odd dimension and at least two when its even-dimensional matrix is singular. -/
theorem skew_trace_defect_lower (K : Matrix ι ι ℝ)
    (hcontract : ((1 : Matrix ι ι ℝ) - Kᵀ * K).PosSemidef) (hskew : Kᵀ = -K) :
    let readout := fun A : Matrix ι ι ℝ => (Fintype.card ι : ℝ) - (Aᵀ * A).trace
    (Odd (Fintype.card ι) → 1 ≤ readout K) ∧
      (Even (Fintype.card ι) → K.det = 0 → 2 ≤ readout K) := by
  have hgap := kernel_dim_le_frobenius_deficit K hcontract
  refine ⟨?_, ?_⟩
  · intro hodd
    have hnull := one_le_nullity_of_odd_skew K hskew hodd
    exact (by exact_mod_cast hnull : (1 : ℝ) ≤ (Module.finrank ℝ K.mulVecLin.ker : ℝ)).trans hgap
  · intro heven hdet
    have hnull := two_le_nullity_of_even_singular_skew K hskew heven hdet
    exact (by exact_mod_cast hnull : (2 : ℝ) ≤ (Module.finrank ℝ K.mulVecLin.ker : ℝ)).trans hgap

/-- A singular even-dimensional real skew matrix has a Schur defect of rank at least two. -/
theorem even_singular_skew_defect_rank_lower (K : Matrix ι ι ℝ)
    (hskew : Kᵀ = -K) (heven : Even (Fintype.card ι)) (hsing : K.det = 0) :
    2 ≤ ((1 : Matrix ι ι ℝ) - Kᵀ * K).rank := by
  let D := (1 : Matrix ι ι ℝ) - Kᵀ * K
  have hle : K.mulVecLin.ker ≤ D.mulVecLin.range := by
    intro v hv
    have hk : K *ᵥ v = 0 := LinearMap.mem_ker.mp hv
    refine ⟨v, ?_⟩
    change ((1 : Matrix ι ι ℝ) - Kᵀ * K) *ᵥ v = v
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hk,
      Matrix.mulVec_zero, sub_zero]
  exact (two_le_nullity_of_even_singular_skew K hskew heven hsing).trans
    (Submodule.finrank_mono hle)

#print axioms det_skew_odd
#print axioms trace_le_rank_of_complement_posSemidef
#print axioms skew_trace_defect_lower
#print axioms even_singular_skew_defect_rank_lower

end D5.S3.LinearAlgebra.Matrix.RealSkewSpectralBounds
