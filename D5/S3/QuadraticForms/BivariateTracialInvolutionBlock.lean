/- GID: D5/S3/QuadraticForms/BivariateTracialInvolutionBlock
   generality: G
   mirror-B: D5/B/S3/QuadraticForms/BivariateTracialInvolutionBlock
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Actual block trace and Frobenius estimates for the bivariate quartic involution moment compression. -/
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Matrix.Block
import Mathlib.Tactic

open Matrix BigOperators
noncomputable section
set_option autoImplicit false
namespace D5.S3.QuadraticForms.BivariateTracialInvolutionBlock
variable {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]

def blockX (A : Matrix p p ℝ) (B : Matrix p q ℝ) (C : Matrix q q ℝ) : Matrix (p ⊕ q) (p ⊕ q) ℝ :=
  Matrix.fromBlocks A B Bᵀ C

def blockY : Matrix (p ⊕ q) (p ⊕ q) ℝ :=
  Matrix.fromBlocks 1 0 0 (-1)

omit [DecidableEq p] [DecidableEq q] in
lemma trace_fromBlocks (A : Matrix p p ℝ) (B : Matrix p q ℝ) (C : Matrix q p ℝ) (D : Matrix q q ℝ) :
    Matrix.trace (Matrix.fromBlocks A B C D) = Matrix.trace A + Matrix.trace D := by
  simp [Matrix.trace, Fintype.sum_sum_type]

lemma blockY_sq : (blockY : Matrix (p ⊕ q) (p ⊕ q) ℝ)^2 = 1 := by
  simp [blockY, pow_two, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]

lemma blockX_sq (A : Matrix p p ℝ) (B : Matrix p q ℝ) (C : Matrix q q ℝ) :
    blockX A B C ^ 2 = Matrix.fromBlocks (A*A+B*Bᵀ) (A*B+B*C)
      (Bᵀ*A+C*Bᵀ) (Bᵀ*B+C*C) := by
  simp [blockX, pow_two, Matrix.fromBlocks_multiply]

omit [DecidableEq p] [DecidableEq q] in
lemma trace_X (A : Matrix p p ℝ) (B : Matrix p q ℝ) (C : Matrix q q ℝ) :
    (blockX A B C).trace = A.trace+C.trace := trace_fromBlocks ..

lemma trace_XY (A : Matrix p p ℝ) (B : Matrix p q ℝ) (C : Matrix q q ℝ) :
    (blockX A B C * blockY).trace = A.trace-C.trace := by
  simp [blockX, blockY, Matrix.fromBlocks_multiply, trace_fromBlocks, sub_eq_add_neg]

lemma trace_X2 (A : Matrix p p ℝ) (B : Matrix p q ℝ) (C : Matrix q q ℝ) :
    (blockX A B C ^ 2).trace = (A^2).trace+(C^2).trace+2*(B*Bᵀ).trace := by
  rw [blockX_sq, trace_fromBlocks]
  simp only [Matrix.trace_add, pow_two, Matrix.trace_mul_comm Bᵀ B]
  ring

lemma trace_X2Y (A : Matrix p p ℝ) (B : Matrix p q ℝ) (C : Matrix q q ℝ) :
    (blockX A B C ^ 2 * blockY).trace = (A^2).trace-(C^2).trace := by
  rw [blockX_sq]
  simp only [blockY, Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero, add_zero,
    Matrix.mul_neg, Matrix.trace_neg, zero_add, trace_fromBlocks, Matrix.trace_add, pow_two,
    Matrix.trace_mul_comm Bᵀ B]
  ring

lemma trace_XYXY (A : Matrix p p ℝ) (B : Matrix p q ℝ) (C : Matrix q q ℝ) :
    ((blockX A B C * blockY)^2).trace = (A^2).trace+(C^2).trace-2*(B*Bᵀ).trace := by
  simp only [blockX, blockY, pow_two, Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero,
    add_zero, Matrix.mul_neg, zero_add, Matrix.neg_mul, neg_neg, trace_fromBlocks, Matrix.trace_add,
    Matrix.trace_neg, Matrix.trace_mul_comm Bᵀ B]
  ring

lemma trace_X3 (A : Matrix p p ℝ) (B : Matrix p q ℝ) (C : Matrix q q ℝ) :
    (blockX A B C ^ 3).trace = (A^3).trace+(C^3).trace+
      3*(A*(B*Bᵀ)).trace+3*(C*(Bᵀ*B)).trace := by
  rw [show (3:ℕ) = 2+1 by norm_num, pow_succ, blockX_sq]
  simp only [blockX, Matrix.fromBlocks_multiply, trace_fromBlocks, Matrix.add_mul, Matrix.trace_add]
  rw [Matrix.trace_mul_cycle B C Bᵀ, Matrix.trace_mul_cycle Bᵀ A B,
    Matrix.trace_mul_cycle B Bᵀ A, Matrix.trace_mul_cycle Bᵀ B C]
  simp only [pow_succ, pow_zero, Matrix.one_mul, ← Matrix.mul_assoc]
  ring

lemma trace_X3Y (A : Matrix p p ℝ) (B : Matrix p q ℝ) (C : Matrix q q ℝ) :
    (blockX A B C ^ 3 * blockY).trace = (A^3).trace-(C^3).trace+
      (A*(B*Bᵀ)).trace-(C*(Bᵀ*B)).trace := by
  rw [show (3:ℕ) = 2+1 by norm_num, pow_succ, blockX_sq]
  simp only [blockX, blockY, Matrix.fromBlocks_multiply, Matrix.add_mul,
    Matrix.mul_one, Matrix.mul_zero, Matrix.mul_neg, zero_add, add_zero, trace_fromBlocks,
    Matrix.trace_neg, Matrix.trace_add]
  rw [Matrix.trace_mul_cycle B C Bᵀ, Matrix.trace_mul_cycle Bᵀ A B,
    Matrix.trace_mul_cycle B Bᵀ A, Matrix.trace_mul_cycle Bᵀ B C]
  simp only [pow_succ, pow_zero, Matrix.one_mul, ← Matrix.mul_assoc]
  ring

lemma trace_cycle4 {i j k l : Type*} [Fintype i] [Fintype j] [Fintype k] [Fintype l]
    (A : Matrix i j ℝ) (B : Matrix j k ℝ) (C : Matrix k l ℝ) (D : Matrix l i ℝ) :
    (A*B*(C*D)).trace = (D*A*(B*C)).trace := by
  calc
    _ = (A*B*C*D).trace := by simp [Matrix.mul_assoc]
    _ = (D*(A*B*C)).trace := Matrix.trace_mul_comm ..
    _ = _ := by simp [Matrix.mul_assoc]

lemma trace_X4 (A : Matrix p p ℝ) (B : Matrix p q ℝ) (C : Matrix q q ℝ) :
    (blockX A B C ^ 4).trace = (A^4).trace+(C^4).trace+
      4*(A^2*(B*Bᵀ)).trace+4*(C^2*(Bᵀ*B)).trace+
      4*(A*B*C*Bᵀ).trace+2*((B*Bᵀ)^2).trace := by
  rw [show (4:ℕ) = 2*2 by norm_num, pow_mul, blockX_sq, pow_two]
  simp only [Matrix.fromBlocks_multiply, Matrix.add_mul, Matrix.mul_add, trace_fromBlocks, Matrix.trace_add]
  rw [Matrix.trace_mul_comm (B*Bᵀ) (A*A), trace_cycle4 A B Bᵀ A, trace_cycle4 B C Bᵀ A]
  rw [trace_cycle4 B C C Bᵀ, Matrix.trace_mul_comm (Bᵀ*B) (C*C), ← trace_cycle4 A A B Bᵀ]
  rw [Matrix.trace_mul_comm (C*Bᵀ) (A*B), ← trace_cycle4 A B C Bᵀ, trace_cycle4 C Bᵀ B C]
  rw [trace_cycle4 Bᵀ B Bᵀ B]
  simp only [pow_mul, pow_two, ← Matrix.mul_assoc]
  ring

omit [DecidableEq p] [DecidableEq q] [Fintype p] in
lemma rowGram_symmetric (B : Matrix p q ℝ) : (B*Bᵀ)ᵀ = B*Bᵀ := by
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]

omit [DecidableEq q] in
lemma trace_square_rowGram (B : Matrix p q ℝ) :
    trace ((B*Bᵀ)^2) = ∑ i : p, ∑ j : p, ((B*Bᵀ) i j)^2 := by
  calc
    _ = ∑ i : p, ∑ j : p, (B*Bᵀ) i j * (B*Bᵀ) j i := by
      rw [pow_two]
      rfl
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      have hs := congrArg (fun C : Matrix p p ℝ => C i j) (rowGram_symmetric B)
      change (B*Bᵀ) j i = (B*Bᵀ) i j at hs
      rw [hs,pow_two]

omit [DecidableEq q] in
lemma row_square_budget (B : Matrix p q ℝ) :
    (∑ i : p, (∑ j : q, (B i j)^2)^2) ≤ trace ((B*Bᵀ)^2) := by
  rw [trace_square_rowGram]
  apply Finset.sum_le_sum
  intro i hi
  have h : (B*Bᵀ) i i = ∑ j : q, (B i j)^2 := by
    simp [Matrix.mul_apply, Matrix.transpose_apply, pow_two]
  rw [← h]
  exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ((B*Bᵀ) i j)) (Finset.mem_univ i)

lemma trace_square_col_row (B : Matrix p q ℝ) :
    trace ((Bᵀ*B)^2) = trace ((B*Bᵀ)^2) := by
  rw [pow_two, pow_two, trace_cycle4 Bᵀ B Bᵀ B]

lemma col_square_budget (B : Matrix p q ℝ) :
    (∑ j : q, (∑ i : p, (B i j)^2)^2) ≤ trace ((B*Bᵀ)^2) := by
  have h := row_square_budget Bᵀ
  rw [Matrix.transpose_transpose, trace_square_col_row] at h
  exact h

end D5.S3.QuadraticForms.BivariateTracialInvolutionBlock
