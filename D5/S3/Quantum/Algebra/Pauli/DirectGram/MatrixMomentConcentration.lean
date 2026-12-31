/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/MatrixMomentConcentration
   generality: G
   mirror-B: none(waiver:Internal MatrixMomentConcentration definitions or conditional support imported on the Consumer proof path; no independent exposition claim.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: none
   digest: Parameterized definitions and conditional proof composition; no fixed numerical certificate is asserted by this source role. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.SingularConcentration
import D5.S3.Quantum.Schatten.CompoundMatrices
import D5.S3.Quantum.Foundation.FiniteTraceDistance
import Mathlib.Analysis.Matrix.Order

/- Actual-matrix consumer of the scalar concentration lemma. This persistent
draft has not been elaborated. All finite certificate inputs remain separate. -/

noncomputable section

open Matrix
open scoped BigOperators ComplexOrder

namespace PauliDirectGramDraft.MatrixMomentConcentration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open D5.S3.Quantum.Foundation.FiniteTraceDistance

/-- The public trace-norm variational theorem and actual SVD give the
needed lower bound without another spectral definition of trace norm. -/
theorem sum_singular_le_traceNorm (B : Matrix ι ι ℂ) :
    (∑ i, singularValues B i) ≤ traceNorm B := by
  obtain ⟨U, V, h⟩ := exists_svd_sqrt_eigenvalues B
  let D : Matrix ι ι ℂ := Matrix.diagonal (fun i => (singularValues B i : ℂ))
  have hB : B = U.val * D * V.valᴴ := by
    simpa only [D, singularValues, Matrix.conjTranspose_conjTranspose] using h
  let R : Matrix.unitaryGroup ι ℂ := V * star U
  have hU : U.valᴴ * U.val = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property
  have hV : V.valᴴ * V.val = 1 := Matrix.mem_unitaryGroup_iff'.mp V.property
  have ht : ((R.val * B).trace).re = ∑ i, singularValues B i := by
    conv_lhs => rw [hB]
    have he : (R.val * (U.val * D * V.valᴴ)).trace = D.trace := by
      change (V.val * U.valᴴ * (U.val * D * V.valᴴ)).trace = D.trace
      simp [Matrix.mul_assoc, hU, Matrix.trace_mul_comm, hV]
    rw [he]
    simp [D, Matrix.trace]
  exact (traceNorm_eq_max_re_tr_U B).2 ⟨R, ht⟩

open scoped Matrix.Norms.L2Operator in
/-- The existing actual SVD identifies the operator norm with the norm
of the singular-value list. -/
theorem operatorNorm_eq_singular_norm (B : Matrix ι ι ℂ) :
    ‖B‖ = ‖(fun i => (singularValues B i : ℂ))‖ := by
  obtain ⟨U, V, h⟩ := exists_svd_sqrt_eigenvalues B
  have hB : B = U.val * Matrix.diagonal (fun i => (singularValues B i : ℂ)) * V.valᴴ := by
    simpa only [singularValues, Matrix.conjTranspose_conjTranspose] using h
  conv_lhs => rw [hB]
  simp only [← Matrix.star_eq_conjTranspose]
  rw [CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem V.property),
    CStarRing.norm_mem_unitary_mul _ U.property, Matrix.l2_opNorm_diagonal]

/-- Evaluate a power trace in the existing Hermitian eigenbasis. -/
theorem trace_power (G : Matrix ι ι ℂ) (hG : G.IsHermitian) (k : ℕ) :
    (Matrix.trace (G ^ k)).re = ∑ i, (hG.eigenvalues i)^k := by
  have hpow : G ^ k =
      Unitary.conjStarAlgAut ℂ _ hG.eigenvectorUnitary
        (Matrix.diagonal (fun i => (hG.eigenvalues i : ℂ)^k)) := by
    conv_lhs => rw [hG.spectral_theorem]
    rw [← map_pow]
    congr 1
    simp only [Matrix.diagonal_pow]
    congr 1
  rw [hpow]
  rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
    Unitary.coe_star_mul_self, one_mul, Matrix.trace_diagonal, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

/-- Squared singular values have the actual unnormalized Gram trace. -/
theorem singular_second (B : Matrix ι ι ℂ) :
    (∑ i, (singularValues B i)^2) = (Matrix.trace (Bᴴ * B)).re := by
  have hG : (Bᴴ * B).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self B
  have ht := trace_power (Bᴴ * B) hG 1
  simp only [pow_one] at ht
  rw [ht]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [singularValues, Matrix.conjTranspose_conjTranspose] using
    (Real.sq_sqrt (Matrix.eigenvalues_conjTranspose_mul_self_nonneg B i))

/-- Fourth powers have the actual squared-Gram trace, with no normality
or Hermiticity requirement on the original matrix. -/
theorem singular_fourth (B : Matrix ι ι ℂ) :
    (∑ i, (singularValues B i)^4) = (Matrix.trace ((Bᴴ * B)^2)).re := by
  have hG : (Bᴴ * B).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self B
  rw [trace_power (Bᴴ * B) hG 2]
  apply Finset.sum_congr rfl
  intro i _
  have hs : (singularValues B i)^2 = hG.eigenvalues i := by
    simpa only [singularValues, Matrix.conjTranspose_conjTranspose] using
      (Real.sq_sqrt (Matrix.eigenvalues_conjTranspose_mul_self_nonneg B i))
  calc
    (singularValues B i)^4 = ((singularValues B i)^2)^2 := by ring
    _ = (hG.eigenvalues i)^2 := by rw [hs]

/-- A nonzero actual matrix has strictly positive Gram trace. -/
theorem trace_second_pos (B : Matrix ι ι ℂ) (hne : B ≠ 0) :
    0 < (Matrix.trace (Bᴴ * B)).re := by
  obtain ⟨hr, hi⟩ := Complex.nonneg_iff.mp
    (Matrix.posSemidef_conjTranspose_mul_self B).trace_nonneg
  apply lt_of_le_of_ne hr
  intro hz
  apply hne
  apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
  apply Complex.ext
  · exact hz.symm
  · exact hi.symm

/-- The uniform quantitative fourth-moment certificate excludes a nuclear
mass concentrated at any singular value. The finite certificate supplying
the premise is not assumed to have passed by this generic consumer. -/
theorem twice_singular_lt_sum_of_quantitative
    (B : Matrix ι ι ℂ) (hne : B ≠ 0)
    (hbound : 3200 * (Matrix.trace ((Bᴴ * B)^2)).re ≤
      1599 * ((Matrix.trace (Bᴴ * B)).re)^2) (k : ι) :
    2 * singularValues B k < ∑ i, singularValues B i := by
  have hpos := trace_second_pos B hne
  have hsq : 0 < ((Matrix.trace (Bᴴ * B)).re)^2 := sq_pos_of_pos hpos
  have hgap : 2 * (Matrix.trace ((Bᴴ * B)^2)).re <
      ((Matrix.trace (Bᴴ * B)).re)^2 := by
    nlinarith
  have hfinite : 2 * ∑ i, (singularValues B i)^4 <
      (∑ i, (singularValues B i)^2)^2 := by
    simpa only [singular_second, singular_fourth] using hgap
  exact SingularConcentration.twice_entry_lt_total_of_fourth_gap
    (singularValues B) (singularValues_nonneg B) hfinite k

open scoped Matrix.Norms.L2Operator in
/-- The quantitative moment bound implies the actual strict nuclear/operator
norm bound. This has no additional Hermiticity or trace-zero assumption. -/
theorem twice_operatorNorm_lt_traceNorm_of_quantitative
    (B : Matrix ι ι ℂ) (hne : B ≠ 0)
    (hbound : 3200 * (Matrix.trace ((Bᴴ * B)^2)).re ≤
      1599 * ((Matrix.trace (Bᴴ * B)).re)^2) :
    2 * ‖B‖ < traceNorm B := by
  classical
  have hnonempty : Nonempty ι := by
    by_contra h
    have hempty : IsEmpty ι := not_nonempty_iff.mp h
    letI := hempty
    apply hne
    ext i j
    exact isEmptyElim i
  letI := hnonempty
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ (singularValues B)
    (Finset.univ_nonempty_iff.mpr hnonempty)
  have hnorm : ‖(fun i => (singularValues B i : ℂ))‖ = singularValues B k := by
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg (singularValues_nonneg B k)).mpr
      intro i
      simpa only [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (singularValues_nonneg B i)] using hk i (Finset.mem_univ i)
    · have h := norm_le_pi_norm (fun i => (singularValues B i : ℂ)) k
      simpa only [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (singularValues_nonneg B k)] using h
  rw [operatorNorm_eq_singular_norm, hnorm]
  exact (twice_singular_lt_sum_of_quantitative B hne hbound k).trans_le
    (sum_singular_le_traceNorm B)

end PauliDirectGramDraft.MatrixMomentConcentration
