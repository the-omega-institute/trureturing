/- GID: D5/S3/Quantum/BlockNorm/FourPhasePencilCompression
   generality: G
   mirror-B: D5/B/S3/Quantum/BlockNorm/FourPhasePencilCompression
   mirror-E: none(waiver:kernel-checked-matrix-proof)
   anchors: []
   utility: none
   digest: Four unit phases control three coefficients of a contractive pencil applied to a vector polynomial. -/

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! # Four-phase pencil compression -/

set_option autoImplicit false

namespace D5.S3.Quantum.BlockNorm.FourPhasePencilCompression

open Complex
open scoped Matrix.Norms.L2Operator

section Coefficients

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [InnerProductSpace ℂ E] [InnerProductSpace ℂ F]

private theorem four_phase_sum (a b c : F) :
    ‖a + c + b‖ ^ 2 + ‖a + c - b‖ ^ 2 +
      (‖a - c + I • b‖ ^ 2 + ‖a - c - I • b‖ ^ 2) =
    4 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
  rw [parallelogram_law_with_norm ℂ (a + c) b,
    parallelogram_law_with_norm ℂ (a - c) (I • b), norm_smul, norm_I, one_mul]
  linarith [parallelogram_law_with_norm ℂ a c]

/-- A four-phase contractive pencil controls the first three output coefficients. -/
theorem sum_sq_coefficients_le (A B : E →ₗ[ℂ] F)
    (h : ∀ z : ℂ, z = 1 ∨ z = -1 ∨ z = I ∨ z = -I →
      ∀ v, ‖A v + z • B v‖ ≤ ‖v‖) (x y : E) :
    ‖A x‖ ^ 2 + ‖A y + B x‖ ^ 2 + ‖B y‖ ^ 2 ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  have expanded (z : ℂ) (hz : z = 1 ∨ z = -1 ∨ z = I ∨ z = -I) :
      ‖A x + z • (A y + B x) + (z*z) • B y‖ ^ 2 ≤ ‖x + z • y‖ ^ 2 := by
    rw [show A x + z • (A y + B x) + (z*z) • B y =
        A (x + z • y) + z • B (x + z • y) by
      simp only [map_add, map_smul, smul_add, smul_smul]; abel]
    exact pow_le_pow_left₀ (norm_nonneg _) (h z hz _) 2
  have hp := expanded 1 (Or.inl rfl)
  have hm := expanded (-1) (Or.inr (Or.inl rfl))
  have hi := expanded I (Or.inr (Or.inr (Or.inl rfl)))
  have hn := expanded (-I) (Or.inr (Or.inr (Or.inr rfl)))
  simp only [one_smul, one_mul] at hp
  simp only [neg_smul, one_smul, neg_mul_neg, one_mul, ← sub_eq_add_neg] at hm
  simp only [I_mul_I, neg_smul, one_smul, ← sub_eq_add_neg] at hi
  simp only [neg_mul_neg, I_mul_I, neg_smul, one_smul, ← sub_eq_add_neg] at hn
  rw [show A x + (A y + B x) + B y = A x + B y + (A y + B x) by abel] at hp
  rw [show A x - (A y + B x) + B y = A x + B y - (A y + B x) by abel] at hm
  rw [show A x + I • (A y + B x) - B y = A x - B y + I • (A y + B x) by abel] at hi
  rw [show A x - I • (A y + B x) - B y = A x - B y - I • (A y + B x) by abel] at hn
  have hout := four_phase_sum (A x) (A y + B x) (B y)
  have hin1 := parallelogram_law_with_norm ℂ x y
  have hin2 := parallelogram_law_with_norm ℂ x (I • y)
  rw [norm_smul, norm_I, one_mul] at hin2
  linarith

end Coefficients

private theorem norm_sq_sum_index {ι : Type*} [Fintype ι]
    (v : EuclideanSpace ℂ (ι ⊕ ι)) :
    ‖v‖ ^ 2 =
      ‖(WithLp.toLp 2 (v.ofLp ∘ Sum.inl) : EuclideanSpace ℂ ι)‖ ^ 2 +
      ‖(WithLp.toLp 2 (v.ofLp ∘ Sum.inr) : EuclideanSpace ℂ ι)‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
  rfl

/-- Contractivity of a matrix pencil at the four fourth roots of unity implies
contractivity of its two-slot lower triangular Toeplitz block. -/
theorem norm_fromBlocks_lowerToeplitz_le_one_of_four_phases
    {ι : Type*} [Fintype ι] [DecidableEq ι] (C W : Matrix ι ι ℂ)
    (hOne : ‖C + W‖ ≤ 1) (hNegOne : ‖C - W‖ ≤ 1)
    (hI : ‖C + Complex.I • W‖ ≤ 1) (hNegI : ‖C - Complex.I • W‖ ≤ 1) :
    ‖Matrix.fromBlocks C 0 W C‖ ≤ 1 := by
  let A := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) C
  let B := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) W
  have pencil (z : ℂ) (hz : z = 1 ∨ z = -1 ∨ z = I ∨ z = -I)
      (v : EuclideanSpace ℂ ι) : ‖A v + z • B v‖ ≤ ‖v‖ := by
    have hzNorm : ‖C + z • W‖ ≤ 1 := by
      rcases hz with rfl | rfl | rfl | rfl
      · simpa only [one_smul] using hOne
      · simpa only [neg_smul, one_smul, ← sub_eq_add_neg] using hNegOne
      · exact hI
      · simpa only [neg_smul, ← sub_eq_add_neg] using hNegI
    calc
      ‖A v + z • B v‖ = ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (C + z • W) v‖ := by
        simp only [map_add, map_smul, add_apply,
          smul_apply, A, B]
      _ ≤ ‖C + z • W‖ * ‖v‖ := by
        rw [← Matrix.l2_opNorm_toEuclideanCLM]
        exact (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (C + z • W)).le_opNorm v
      _ ≤ ‖v‖ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hzNorm (norm_nonneg v)
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  let x : EuclideanSpace ℂ ι := WithLp.toLp 2 (v.ofLp ∘ Sum.inl)
  let y : EuclideanSpace ℂ ι := WithLp.toLp 2 (v.ofLp ∘ Sum.inr)
  let out := Matrix.toEuclideanCLM (n := ι ⊕ ι) (𝕜 := ℂ) (Matrix.fromBlocks C 0 W C) v
  have hin : ‖v‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := norm_sq_sum_index v
  have hout : ‖out‖ ^ 2 = ‖A x‖ ^ 2 + ‖B x + A y‖ ^ 2 := by
    rw [norm_sq_sum_index out]
    simp only [out, Matrix.ofLp_toEuclideanCLM, Matrix.fromBlocks_mulVec,
      Matrix.zero_mulVec, add_zero]
    rfl
  have hcoeff := sum_sq_coefficients_le A.toLinearMap B.toLinearMap pencil x y
  change ‖A x‖ ^ 2 + ‖A y + B x‖ ^ 2 + ‖B y‖ ^ 2 ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 at hcoeff
  rw [add_comm (A y) (B x)] at hcoeff
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  change ‖out‖ ^ 2 ≤ ‖v‖ ^ 2
  rw [hout, hin]
  exact le_trans (le_add_of_nonneg_right (sq_nonneg ‖B y‖)) hcoeff

end D5.S3.Quantum.BlockNorm.FourPhasePencilCompression
