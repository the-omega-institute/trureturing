/- GID: D5/S3/Quantum/Analysis/NullConeGravity/WeightedDifferenceDeterminant
   generality: G
   mirror-B: D5/B/S3/Quantum/Analysis/NullConeGravity/WeightedDifferenceDeterminant
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact weighted zero-mean difference reconstruction and retained-coordinate determinant. -/

module

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Omega original.

The weighted zero-sum hyperplane is parametrized by adjacent differences
of the normalized samples. The matrix of retained weighted coordinates
factors into a diagonal matrix, a rank-one correction and suffix sums.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix
open scoped BigOperators

namespace D5.S3.Quantum.Analysis.NullConeGravity.WeightedDifferenceDeterminant

/-- Positive grid weights, with the terminal sample distinguished. -/
structure GridWeights where
  n : ℕ
  retained : Fin n → ℝ
  terminal : ℝ

/-- Total sample weight. -/
def total (w : GridWeights) : ℝ := w.terminal+∑ i, w.retained i

/-- Upper triangular suffix-sum matrix. -/
def suffixMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i ≤ j then 1 else 0

/-- The weighted centering correction on the retained coordinates. -/
noncomputable def centerMatrix (w : GridWeights) : Matrix (Fin w.n) (Fin w.n) ℝ :=
  1 + replicateCol (Fin 1) (fun _ : Fin w.n => (-1 : ℝ)) *
       replicateRow (Fin 1) (fun i => w.retained i/total w)

/-- Matrix converting adjacent differences to retained weighted samples. -/
noncomputable def weightedMatrix (w : GridWeights) : Matrix (Fin w.n) (Fin w.n) ℝ :=
  -(diagonal w.retained * centerMatrix w * suffixMatrix w.n)

/-- Determinant of the actual retained-coordinate matrix. -/
noncomputable def weightedDeterminant (w : GridWeights) : ℝ := (weightedMatrix w).det

/-- Suffix sum for a sample position, including the terminal zero. -/
def suffix {n : ℕ} (y : Fin n → ℝ) (i : Fin (n+1)) : ℝ :=
  ∑ j : Fin n, if i.val ≤ j.val then y j else 0

private theorem suffix_last {n : ℕ} (y : Fin n → ℝ) : suffix y (Fin.last n) = 0 := by
  unfold suffix
  apply Finset.sum_eq_zero
  intro j hj
  simp

private theorem suffix_difference {n : ℕ} (y : Fin n → ℝ) (i : Fin n) :
    suffix y i.castSucc-suffix y i.succ = y i := by
  unfold suffix
  rw [← Finset.sum_sub_distrib]
  calc
    _ = ∑ j : Fin n, if j = i then y j else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      simp only [Fin.val_castSucc, Fin.val_succ]
      by_cases he : j = i
      · subst j
        simp
      · have hn : j.val ≠ i.val := fun h => he (Fin.ext h)
        by_cases hle : i.val ≤ j.val
        · have hnext : i.val + 1 ≤ j.val := by omega
          simp only [hle,hnext,he,ite_true,ite_false,sub_self]
        · have hnext : ¬ i.val + 1 ≤ j.val := by omega
          simp only [hle,hnext,he,ite_false,sub_zero]
    _ = _ := by simp

private theorem suffix_mulVec {n : ℕ} (y : Fin n → ℝ) (i : Fin n) :
    (suffixMatrix n *ᵥ y) i = suffix y i.castSucc := by
  unfold suffixMatrix suffix Matrix.mulVec dotProduct
  apply Finset.sum_congr rfl
  intro j hj
  by_cases h : i ≤ j <;> simp [h]

private theorem suffix_det (n : ℕ) : (suffixMatrix n).det = 1 := by
  have hu : (suffixMatrix n).IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    simp [suffixMatrix, not_le.mpr hij]
  rw [Matrix.det_of_isUpperTriangular hu]
  simp [suffixMatrix]

private theorem center_det (w : GridWeights) (hS : total w ≠ 0) :
    (centerMatrix w).det = w.terminal/total w := by
  have hdet := Matrix.det_one_add_replicateCol_mul_replicateRow (ι := Fin 1)
    (fun _ : Fin w.n => (-1 : ℝ)) (fun i => w.retained i/total w)
  change (centerMatrix w).det = _ at hdet
  rw [hdet]
  unfold dotProduct
  have hs : ∑ i : Fin w.n, w.retained i/total w*(-1) =
      -(∑ i : Fin w.n, w.retained i)/total w := by
    simp_rw [mul_neg_one]
    rw [Finset.sum_neg_distrib]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul]
    ring
  rw [hs]
  field_simp [hS]
  unfold total
  ring

/-- Weighted zero-mean reconstruction and exact absolute forward Jacobian. -/
theorem weighted_difference_determinant :
    let observe := weightedDeterminant
    ∀ w : GridWeights,
    (∀ i, 0 < w.retained i) → 0 < w.terminal →
      |observe w| = (w.terminal * ∏ i, w.retained i)/total w ∧
      ∀ y : Fin w.n → ℝ,
        ∃ v : Fin (w.n+1) → ℝ,
          (∀ i : Fin w.n, v i.succ-v i.castSucc = y i) ∧
          w.terminal*v (Fin.last w.n)+∑ i, w.retained i*v i.castSucc = 0 ∧
          (∀ i : Fin w.n, (weightedMatrix w *ᵥ y) i = w.retained i*v i.castSucc) ∧
          ∀ v' : Fin (w.n+1) → ℝ,
            (∀ i : Fin w.n, v' i.succ-v' i.castSucc = y i) →
            w.terminal*v' (Fin.last w.n)+∑ i, w.retained i*v' i.castSucc = 0 →
            v' = v := by
  dsimp only
  intro w hp hl
  have hs : 0 < total w := by
    unfold total
    exact add_pos_of_pos_of_nonneg hl (Finset.sum_nonneg fun i hi => (hp i).le)
  constructor
  · unfold weightedDeterminant weightedMatrix
    rw [Matrix.det_neg, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
      suffix_det, center_det w hs.ne']
    rw [mul_one, abs_mul, abs_pow]
    simp only [abs_neg, abs_one, one_pow, one_mul]
    have hprod : 0 ≤ ∏ i, w.retained i := Finset.prod_nonneg fun i hi => (hp i).le
    rw [abs_of_nonneg (mul_nonneg hprod (div_nonneg hl.le hs.le))]
    ring
  intro y
  let C := (∑ i : Fin w.n, w.retained i*suffix y i.castSucc)/total w
  let v := fun i : Fin (w.n+1) => C-suffix y i
  have hvDiff : ∀ i : Fin w.n, v i.succ-v i.castSucc = y i := by
    intro i
    dsimp [v]
    linarith [suffix_difference y i]
  have hvSum : w.terminal*v (Fin.last w.n)+∑ i, w.retained i*v i.castSucc = 0 := by
    dsimp [v]
    rw [suffix_last, sub_zero]
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hC : total w*C = ∑ i : Fin w.n, w.retained i*suffix y i.castSucc := by
      dsimp [C]
      field_simp [hs.ne']
    unfold total at hC
    linarith
  refine ⟨v, hvDiff, hvSum, ?_, ?_⟩
  · intro i
    let z := suffixMatrix w.n *ᵥ y
    have hsum : (fun j : Fin w.n => w.retained j/total w) ⬝ᵥ z = C := by
      unfold dotProduct C
      dsimp [z]
      simp_rw [suffix_mulVec, div_eq_mul_inv]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    have hcenter : (centerMatrix w *ᵥ z) i = z i-C := by
      unfold centerMatrix
      rw [Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.replicateRow_mulVec_eq_const, hsum]
      simp [Matrix.mulVec, dotProduct, Matrix.replicateCol_apply, sub_eq_add_neg]
    unfold weightedMatrix
    rw [Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    change -((diagonal w.retained *ᵥ (centerMatrix w *ᵥ z)) i) = _
    rw [Matrix.mulVec_diagonal,hcenter]
    dsimp [z,v]
    rw [suffix_mulVec]
    ring
  · intro v' hd hdSum
    let a := v' 0 - v 0
    have hc : ∀ i : Fin (w.n+1), v' i-v i = a := by
      intro i
      induction i using Fin.induction with
      | zero => rfl
      | succ j hj =>
        linarith [hd j,hvDiff j]
    have hsum : w.terminal*(v' (Fin.last w.n)-v (Fin.last w.n))+
        ∑ i, w.retained i*(v' i.castSucc-v i.castSucc) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      linarith
    simp_rw [hc, ← Finset.sum_mul] at hsum
    have ha : total w*a = 0 := by
      unfold total
      linarith
    have hzero : a = 0 := (mul_eq_zero.mp ha).resolve_left hs.ne'
    funext i
    linarith [hc i]

end D5.S3.Quantum.Analysis.NullConeGravity.WeightedDifferenceDeterminant
