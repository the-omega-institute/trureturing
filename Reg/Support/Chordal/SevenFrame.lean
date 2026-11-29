import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SevenFrame

/-! A concrete seven-dimensional frame for the rejection laws of the frame registrations. -/

namespace Reg.Support.SevenFrame

open Finset Matrix KLLChordalGap

private def pairs (i : Fin 28) : Fin 8 × Fin 8 :=
  ([(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7),
    (1,2), (1,3), (1,4), (1,5), (1,6), (1,7),
    (2,3), (2,4), (2,5), (2,6), (2,7),
    (3,4), (3,5), (3,6), (3,7),
    (4,5), (4,6), (4,7), (5,6), (5,7), (6,7)] : List (Fin 8 × Fin 8)).getD i.val (0, 0)

private def rows (i : Fin 28) (j : Fin 8) : ℤ :=
  if j = (pairs i).1 ∨ j = (pairs i).2 then 3 else -1

set_option maxRecDepth 4000 in
private theorem row_sum (i : Fin 28) : ∑ j, rows i j = 0 := by
  revert i
  decide

set_option maxRecDepth 4000 in
private theorem column_dot (j k : Fin 8) :
    (∑ i, rows i j * rows i k) = if j = k then 84 else -12 := by
  revert j k
  decide

set_option maxRecDepth 4000 in
private theorem row_dot (i j : Fin 28) :
    ∑ k, rows i k * rows j k = if i = j then 24 else
      if (pairs i).1 = (pairs j).1 ∨ (pairs i).1 = (pairs j).2 ∨
          (pairs i).2 = (pairs j).1 ∨ (pairs i).2 = (pairs j).2 then 8 else -8 := by
  revert i j
  decide

private def E : Matrix (Fin 28) (Fin 8) ℝ := fun i j => rows i j

private noncomputable def H : Matrix (Fin 28) (Fin 28) ℝ := (1 / 24 : ℝ) • (E * Eᵀ)

private theorem real_row_sum (i : Fin 28) : ∑ j, E i j = 0 := by
  dsimp only [E]
  exact_mod_cast row_sum i

private theorem real_column_dot (j k : Fin 8) :
    (Eᵀ * E) j k = (if j = k then (96 : ℝ) else 0) - 12 := by
  rw [Matrix.mul_apply]
  by_cases h : j = k
  · subst j
    simp only [ite_true, Matrix.transpose_apply, E]
    have hr : (∑ i, rows i k * rows i k) = 84 := by simpa using column_dot k k
    norm_num
    exact_mod_cast hr
  · simp only [h, ite_false, Matrix.transpose_apply, E]
    have hr : (∑ i, rows i j * rows i k) = -12 := by simpa [h] using column_dot j k
    norm_num
    exact_mod_cast hr

private theorem real_rows_mul : E * (Eᵀ * E) = (96 : ℝ) • E := by
  ext i j
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  simp_rw [real_column_dot, mul_sub, sum_sub_distrib, ← sum_mul, real_row_sum, zero_mul, sub_zero,
    mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
  ring

private theorem Hsq : H * H = (4 : ℝ) • H := by
  unfold H
  have h : (E * Eᵀ) * (E * Eᵀ) = (96 : ℝ) • (E * Eᵀ) := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc E Eᵀ E, real_rows_mul, Matrix.smul_mul]
  rw [Matrix.smul_mul, Matrix.mul_smul, h]
  simp only [smul_smul]
  norm_num

private theorem Hsymm : H.IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp [H, Matrix.mul_apply, Matrix.transpose_apply, mul_comm]

private theorem Hdiag (i : Fin 28) : H i i = 1 := by
  have h : (∑ k, E i k * E i k) = 24 := by
    dsimp only [E]
    exact_mod_cast (by simpa using row_dot i i : (∑ k, rows i k * rows i k) = 24)
  norm_num [H, Matrix.mul_apply, Matrix.transpose_apply, h]

private theorem Hoff (i j : Fin 28) (hij : i ≠ j) : |H i j| = 1/3 := by
  have hr := row_dot i j
  rw [ite_eq_right hij] at hr
  split_ifs at hr with h
  · have he : ∑ k, E i k * E j k = 8 := by dsimp only [E]; exact_mod_cast hr
    norm_num [H, Matrix.mul_apply, Matrix.transpose_apply, he]
  · have he : ∑ k, E i k * E j k = -8 := by dsimp only [E]; exact_mod_cast hr
    norm_num [H, Matrix.mul_apply, Matrix.transpose_apply, he]

theorem exists_gram : ∃ A : Matrix (Fin 28) (Fin 28) ℝ,
    A.IsHermitian ∧ A * A = (4 : ℝ) • A ∧ ∀ i, A i i = 1 :=
  ⟨H, Hsymm, Hsq, Hdiag⟩

theorem exists_frame :
    ∃ v : Fin 28 → Fin 7 → ℝ, (∀ i, dot (v i) (v i) = 1) ∧
      (∀ i j, i ≠ j → |dot (v i) (v j)| = 1/3) ∧
      ∀ a b, (∑ i, v i a * v i b) = if a = b then 4 else 0 := by
  obtain ⟨v, hv, ht⟩ := exists_seven_frame_of_gram Hsymm Hsq Hdiag
  exact ⟨v, fun i => (hv i i).trans (Hdiag i),
    fun i j h => by rw [hv]; exact Hoff i j h, ht⟩

theorem frame_tight (v : Fin 28 → Fin 7 → ℝ)
    (ht : ∀ a b, (∑ i, v i a * v i b) = if a = b then 4 else 0)
    (x : Fin 7 → ℝ) : (∑ j, dot x (v j) • v j) = (4 : ℝ) • x := by
  funext a
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dot, sum_mul, mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum, ht, mul_ite, mul_zero]
  simp [mul_comm]

end Reg.Support.SevenFrame
