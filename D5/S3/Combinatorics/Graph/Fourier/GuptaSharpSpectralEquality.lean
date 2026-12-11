/- GID: D5/S3/Combinatorics/Graph/Fourier/GuptaSharpSpectralEquality
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Fourier/GuptaSharpSpectralEquality
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Spectral fourth-moment equality for cyclically labeled adjacency. -/

import Mathlib.Analysis.Complex.Norm
import Mathlib.Basic.Complex.BigOperators
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
The matrix equality criterion in Gupta et al., *Additive energy and Fourier
complexity of graphs*, arXiv:2610.31807v1, Theorem 3.15.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open scoped BigOperators ComplexConjugate
open Matrix Complex

namespace D5.S3.Combinatorics.Graph.Fourier.GuptaSharpSpectralEquality

/-- Two nonzero entries in the same column must have the same row. -/
def ColumnSparse {ι : Type*} (B : Matrix ι ι ℂ) : Prop :=
  ∀ i k j, B i j ≠ 0 → B k j ≠ 0 → i = k

private lemma row_norm_fourth {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℂ) :
    (∑ j, ‖f j‖ ^ 2) ^ 2 =
      (∑ j, ‖f j‖ ^ 4) + ∑ j, ∑ k ∈ Finset.univ.erase j, ‖f j‖ ^ 2 * ‖f k‖ ^ 2 := by
  rw [pow_two, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  conv_lhs =>
    enter [2, j]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  rw [Finset.sum_add_distrib]
  simp_rw [← pow_add]

private lemma trace_fourth_eq_gram {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℂ} (hB : B.IsHermitian) :
    (B ^ 4).trace.re = ∑ i, ∑ j, ‖(B * Bᴴ) i j‖ ^ 2 := by
  let C := B * Bᴴ
  have hC : C.IsHermitian := Matrix.isHermitian_mul_conjTranspose_self B
  have hp : B ^ 4 = C * Cᴴ := by
    rw [hC.eq, show (4 : ℕ) = 2 + 2 by decide, pow_add, pow_two]
    simp only [C, hB.eq]
  rw [hp, Matrix.trace, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq, C]

private lemma trace_fourth_decomposition {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℂ} (hB : B.IsHermitian) :
    (B ^ 4).trace.re = (∑ i, ∑ j, ‖B i j‖ ^ 4) +
      ((∑ i, ∑ j, ∑ k ∈ Finset.univ.erase j, ‖B i j‖ ^ 2 * ‖B i k‖ ^ 2) +
        ∑ i, ∑ j ∈ Finset.univ.erase i, ‖(B * Bᴴ) i j‖ ^ 2) := by
  have hdiag (i : ι) : (B * Bᴴ) i i = ((∑ j, ‖B i j‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
      Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_sum]
  rw [trace_fourth_eq_gram hB]
  conv_lhs =>
    enter [2, i]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdiag, Complex.norm_real,
      Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _), row_norm_fourth, add_assoc]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]

/-- The entrywise fourth moment equals the trace fourth moment exactly when the
Hermitian matrix has at most one nonzero entry per column. -/
theorem trace_fourth_eq_iff_columnSparse {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℂ} (hB : B.IsHermitian) :
    (∑ i, ∑ j, ‖B i j‖ ^ 4) = (B ^ 4).trace.re ↔ ColumnSparse B := by
  have hn (i j : ι) :
      0 ≤ ∑ k ∈ Finset.univ.erase j, ‖B i j‖ ^ 2 * ‖B i k‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hswap (i j : ι) : ‖B i j‖ = ‖B j i‖ := by
    have h := congrArg (fun M : Matrix ι ι ℂ => M i j) hB.eq
    simpa only [Matrix.conjTranspose_apply, Complex.star_def, Complex.norm_conj] using
      (congrArg norm h).symm
  rw [trace_fourth_decomposition hB]
  constructor
  · intro h i k j hi hk
    by_contra hik
    have hpos : 0 < ‖B j i‖ ^ 2 * ‖B j k‖ ^ 2 := by
      rw [hswap j i, hswap j k]
      exact mul_pos (pow_pos (norm_pos_iff.mpr hi) _) (pow_pos (norm_pos_iff.mpr hk) _)
    have hsum : 0 < ∑ l ∈ Finset.univ.erase i, ‖B j i‖ ^ 2 * ‖B j l‖ ^ 2 :=
      lt_of_lt_of_le hpos
        (Finset.single_le_sum (fun l _ => mul_nonneg (sq_nonneg ‖B j i‖) (sq_nonneg ‖B j l‖))
          (Finset.mem_erase.mpr ⟨fun hki => hik hki.symm, Finset.mem_univ k⟩))
    have hrow : 0 < ∑ a, ∑ b, ∑ l ∈ Finset.univ.erase b, ‖B a b‖ ^ 2 * ‖B a l‖ ^ 2 :=
      lt_of_lt_of_le hsum ((Finset.single_le_sum (fun l _ => hn j l) (Finset.mem_univ i)).trans
        (Finset.single_le_sum (fun l _ => Finset.sum_nonneg fun b _ => hn l b)
          (Finset.mem_univ j)))
    have hoff : 0 ≤ ∑ a, ∑ b ∈ Finset.univ.erase a, ‖(B * Bᴴ) a b‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  · intro h
    have hrow (i j k : ι) (hkj : k ≠ j) :
        ‖B i j‖ ^ 2 * ‖B i k‖ ^ 2 = 0 := by
      rw [hswap i j, hswap i k]
      by_cases hj : B j i = 0
      · simp [hj]
      · have hk : B k i = 0 := not_ne_iff.mp (fun hk => hkj (h k j i hk hj))
        simp [hk]
    have hoff (i j : ι) (hji : j ≠ i) : (B * Bᴴ) i j = 0 := by
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro k _
      by_cases hi : B i k = 0
      · simp [hi]
      · have hj : B j k = 0 := not_ne_iff.mp (fun hj => hji (h j i k hj hi))
        simp [hj]
    have hcross (i j : ι) :
        ∑ k ∈ Finset.univ.erase j, ‖B i j‖ ^ 2 * ‖B i k‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun k hk => hrow i j k (Finset.mem_erase.mp hk).1
    have horth (i : ι) : ∑ j ∈ Finset.univ.erase i, ‖(B * Bᴴ) i j‖ ^ 2 = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      simp [hoff i j (Finset.mem_erase.mp hj).1]
    simp [hcross, horth]

end D5.S3.Combinatorics.Graph.Fourier.GuptaSharpSpectralEquality
