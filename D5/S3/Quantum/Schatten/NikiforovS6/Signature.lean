/- GID: D5/S3/Quantum/Schatten/NikiforovS6/Signature
   generality: G
   mirror-B: D5/B/S3/Quantum/Schatten/NikiforovS6/Signature
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A nonsingular principal core retains the actual signature of its symmetric matrix. -/

import D5.S3.Quantum.Schatten.NikiforovS6.SpectralReduction
import D5.S3.QuadraticForms.ActualSignature
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! The actual signature is preserved by full-rank principal compression. -/

namespace D5.S3.Quantum.Schatten.NikiforovS6

open Matrix Unitary QuadraticForm QuadraticMap Module
open D5.S3.QuadraticForms.ActualSignature
open scoped BigOperators

private theorem sig_pos_comp_le {V W : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (Q : QuadraticForm ℝ W) (L : V →ₗ[ℝ] W) : sigPos (Q.comp L) ≤ sigPos Q := by
  obtain ⟨P, hP, hp⟩ := exists_finrank_eq_sigPos_and_posDef (Q.comp L)
  let F := L.comp P.subtype
  have hF : Function.Injective F := by
    apply LinearMap.ker_eq_bot.mp
    apply (LinearMap.ker_eq_bot').mpr
    intro x hx
    by_contra hn
    have hh := hp x hn
    change 0 < Q (F x) at hh
    simp [hx] at hh
  let S := LinearMap.range F
  have he : finrank ℝ S = finrank ℝ P := LinearMap.finrank_range_of_inj hF
  have hs : (Q.restrict S).PosDef := by
    intro y hy
    obtain ⟨x, hx⟩ := y.property
    have hn : x ≠ 0 := by
      intro hz
      apply hy
      apply Subtype.ext
      simpa [hz] using hx.symm
    have hh := hp x hn
    change 0 < Q (F x) at hh
    rw [hx] at hh
    exact hh
  rw [← hP, ← he]
  exact le_sigPos_of_posDef Q hs

private theorem signature_comp_surjective {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (Q : QuadraticForm ℝ W) (L : V →ₗ[ℝ] W) (hL : Function.Surjective L) :
    signature (Q.comp L) = signature Q := by
  obtain ⟨R, hR⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hL)
  have hcomp (P : QuadraticForm ℝ W) : (P.comp L).comp R = P := by
    ext x
    simp only [QuadraticMap.comp_apply]
    have hx := congrArg (fun f : W →ₗ[ℝ] W => f x) hR
    change L (R x) = x at hx
    rw [hx]
  have hh (P : QuadraticForm ℝ W) : sigPos (P.comp L) = sigPos P := by
    apply le_antisymm (sig_pos_comp_le P L)
    have h := sig_pos_comp_le (P.comp L) R
    rw [hcomp] at h
    exact h
  have hneg : -(Q.comp L) = (-Q).comp L := by ext x; rfl
  simp only [signature, sigNeg, hneg, hh]

private theorem quad_congr {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (B : Matrix κ κ ℝ) (R : Matrix κ ι ℝ) :
    (Rᵀ * B * R).toQuadraticForm' = B.toQuadraticForm'.comp R.mulVecLin := by
  ext x
  simp only [Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
    Matrix.toLinearMap₂'_apply', QuadraticMap.comp_apply, Matrix.coe_mulVecLin]
  simp only [← Matrix.mulVec_mulVec, dotProduct_mulVec, Matrix.vecMul_transpose]

/-- Full-rank Schur reconstruction preserves the signature of a symmetric core. -/
theorem principal_core_signature {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (e : Fin k → Fin n)
    (hdet : (A.submatrix e e).det ≠ 0)
    (hSchur : A = A.submatrix id e * (A.submatrix e e)⁻¹ * (A.submatrix id e)ᵀ) :
    signature A.toQuadraticForm' = signature (A.submatrix e e).toQuadraticForm' := by
  let B := A.submatrix e e
  let U := A.submatrix id e
  let R := B⁻¹ * Uᵀ
  have hB : B.IsSymm := hA.submatrix e
  have hd : IsUnit B.det := isUnit_iff_ne_zero.mpr hdet
  have hR : R.rank = Fintype.card (Fin k) := by
    rw [show R = B⁻¹ * Uᵀ from rfl, Matrix.rank_mul_eq_right_of_isUnit_det _ _,
      Matrix.rank_transpose]
    · apply le_antisymm U.rank_le_card_width
      exact (Matrix.rank_of_det_ne_zero hdet).symm.trans_le
        (show B.rank ≤ U.rank from Matrix.rank_submatrix_le U e id)
    · exact Matrix.isUnit_nonsing_inv_det B hd
  have hsurj : Function.Surjective R.mulVecLin := Matrix.mulVec_surjective_iff_rank_eq_card.mpr hR
  have hfactor : A = Rᵀ * B * R := by
    change A = (B⁻¹ * Uᵀ)ᵀ * B * (B⁻¹ * Uᵀ)
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, hB.inv.eq]
    simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hd]
    simpa only [Matrix.mul_assoc] using hSchur
  calc
    signature A.toQuadraticForm' = signature ((Rᵀ * B * R).toQuadraticForm') := by rw [hfactor]
    _ = signature B.toQuadraticForm' := by rw [quad_congr]; exact signature_comp_surjective _ _ hsurj

private theorem weighted_diagonal {n : ℕ} (w : Fin n → ℝ) :
    (diagonal w).toQuadraticForm' = weightedSumSquares ℝ w := by
  ext x
  simp only [Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
    Matrix.toLinearMap₂'_apply', Matrix.mulVec_diagonal, weightedSumSquares_apply,
    dotProduct, smul_eq_mul, Pi.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- A trace-zero real symmetric matrix whose nonzero eigenvalues have one
absolute value has zero actual signature. -/
theorem flat_signature_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (htrace : A.trace = 0) {s : ℝ} (hs : 0 < s)
    (hf : ∀ i, gramSingularValue A i = 0 ∨ gramSingularValue A i = s) :
    signature A.toQuadraticForm' = 0 := by
  classical
  let D := diagonal hA.eigenvalues
  let V := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hfact : A = V * D * Vᵀ := by
    conv_lhs => rw [hA.spectral_theorem, conjStarAlgAut_apply]
    rfl
  have hV : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.property
  have hVr : Vᵀ.rank = Fintype.card (Fin n) := by
    apply Matrix.rank_of_det_ne_zero
    exact Matrix.det_ne_zero_of_right_inverse (by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hV)
  have hsD : signature A.toQuadraticForm' = signature (weightedSumSquares ℝ hA.eigenvalues) := by
    conv_lhs => rw [hfact, show V * D * Vᵀ = Vᵀᵀ * D * Vᵀ by simp, quad_congr]
    rw [signature_comp_surjective _ _ (Matrix.mulVec_surjective_iff_rank_eq_card.mpr hVr),
      weighted_diagonal]
  rw [hsD, signature, sigPos_weightedSumSquares, sigNeg_weightedSumSquares, Int.sub_eq_zero]
  have he := eigenvalues_of_flat_singular_values hA hf
  let p := Finset.univ.filter (fun i => 0 < hA.eigenvalues i)
  let q := Finset.univ.filter (fun i => hA.eigenvalues i < 0)
  have hex i : hA.eigenvalues i =
      (if 0 < hA.eigenvalues i then s else 0) - (if hA.eigenvalues i < 0 then s else 0) := by
    rcases he i with hi | hi | hi <;> simp [hi, hs, hs.not_gt]
  have ht : (∑ i, hA.eigenvalues i) = 0 := by simpa [hA.trace_eq_sum_eigenvalues] using htrace
  conv at ht =>
    lhs
    arg 2
    intro i
    rw [hex]
  simp only [Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at ht
  have hc : (p.card : ℝ) = q.card := by
    change (p.card : ℝ) * s - q.card * s = 0 at ht
    exact (mul_left_inj' hs.ne').mp (sub_eq_zero.mp ht)
  rw [Set.ncard_eq_toFinset_card, Set.ncard_eq_toFinset_card]
  have hp : ({i | 0 < hA.eigenvalues i} : Set (Fin n)).toFinite.toFinset = p := by ext; simp [p]
  have hq : ({i | hA.eigenvalues i < 0} : Set (Fin n)).toFinite.toFinset = q := by ext; simp [q]
  rw [hp, hq]
  exact_mod_cast hc

end D5.S3.Quantum.Schatten.NikiforovS6
