/- GID: D5/S3/Quantum/AURICOmega/FiniteCopyReadout/FlaggedMixture
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/FiniteCopyReadout/FlaggedMixture
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Orthogonal shift flags realize the weighted normalized one-copy readout. -/

import D5.S3.Quantum.Foundation.FiniteKrausRepresentation
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic

noncomputable section
namespace FiniteCopyFlaggedReadout
open scoped Matrix BigOperators ComplexConjugate ComplexOrder CStarAlgebra
open D5.S3.Quantum.Foundation.FiniteKrausChannel (finite_kraus_quantum_channel)

variable {I M : Type*} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]

private def flaggedEmbedding (p : M → Equiv.Perm I) (m : M) (i : I) : I × M := (p m i,m)

private theorem flaggedEmbedding_injective (p : M → Equiv.Perm I) (m : M) :
    Function.Injective (flaggedEmbedding p m) := fun _ _ h => (p m).injective (congrArg Prod.fst h)

private def flaggedKraus (p : M → Equiv.Perm I) (a : M → ℝ) (m : M) : Matrix (I × M) I ℂ :=
  fun r i => if r = flaggedEmbedding p m i then (a m : ℂ) else 0

private theorem flaggedKraus_completeness (p : M → Equiv.Perm I) (a : M → ℝ)
    (mass : ∑ m, a m ^ 2 = 1) : (∑ m, (flaggedKraus p a m)ᴴ * flaggedKraus p a m) = 1 := by
  have one (m : M) : (flaggedKraus p a m)ᴴ * flaggedKraus p a m = ((a m ^ 2 : ℝ) : ℂ) • 1 := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (flaggedEmbedding p m i)]
    · by_cases same : i = j
      · subst j
        simp [flaggedKraus, Matrix.conjTranspose_apply, Complex.star_def, pow_two]
      · have distinct := (flaggedEmbedding_injective p m).ne same
        simp [flaggedKraus, distinct, Matrix.conjTranspose_apply, Matrix.one_apply_ne same]
    · intro r _ different
      simp [flaggedKraus, different, Matrix.conjTranspose_apply]
    · simp
  simp_rw [one, ← Finset.sum_smul, ← Complex.ofReal_sum, mass, Complex.ofReal_one, one_smul]

private theorem flaggedKraus_at_labels (p : M → Equiv.Perm I) (a : M → ℝ) (X : Matrix I I ℂ)
    (k m n : M) (i j : I) :
    (flaggedKraus p a k * X * (flaggedKraus p a k)ᴴ) (i,m) (j,n) =
      if m = k ∧ n = k then ((a k ^ 2 : ℝ) : ℂ) * X ((p k).symm i) ((p k).symm j) else 0 := by
  have acts (t : I) : (flaggedKraus p a k * X) (i,m) t =
      if m = k then (a k : ℂ) * X ((p k).symm i) t else 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single ((p k).symm i)]
    · simp [flaggedKraus, flaggedEmbedding]
    · intro u _ different
      have ne : i ≠ p k u := fun h => different (by rw [h, Equiv.symm_apply_apply])
      simp [flaggedKraus, flaggedEmbedding, ne]
    · simp
  rw [Matrix.mul_apply, Finset.sum_eq_single ((p k).symm j)]
  · simp only [acts, Matrix.conjTranspose_apply, flaggedKraus, flaggedEmbedding,
      Equiv.apply_symm_apply, Prod.mk.injEq, true_and]
    by_cases row : m = k <;> by_cases col : n = k <;>
      simp [row, col, Complex.star_def, pow_two, mul_right_comm]
  · intro t _ different
    have ne : j ≠ p k t := fun h => different (by rw [h, Equiv.symm_apply_apply])
    simp [flaggedKraus, flaggedEmbedding, ne, Matrix.conjTranspose_apply]
  · simp

/-- Orthogonal shift labels realize the direct sum of the weighted conjugations
as a canonical trace-preserving completely positive channel. -/
theorem canonical_flagged_channel (p : M → Equiv.Perm I) (a : M → ℝ) (mass : ∑ m, a m ^ 2 = 1) :
    ∃ Φ : CompletelyPositiveMap (CStarMatrix I I ℂ) (CStarMatrix (I × M) (I × M) ℂ),
      ∀ (X : Matrix I I ℂ) (i j : I) (m n : M),
      CStarMatrix.ofMatrix.symm (Φ (CStarMatrix.ofMatrix X)) (i,m) (j,n) =
        if m = n then ((a m ^ 2 : ℝ) : ℂ) * X ((p m).symm i) ((p m).symm j) else 0 := by
  obtain ⟨channel, action⟩ := finite_kraus_quantum_channel (flaggedKraus p a)
    (flaggedKraus_completeness p a mass)
  refine ⟨channel.toCompletelyPositiveMap, fun X i j m n => ?_⟩
  rw [action, Matrix.sum_apply]
  simp_rw [flaggedKraus_at_labels]
  rw [Finset.sum_eq_single m]
  · by_cases equal : m = n
    · subst n; simp
    · simp [equal, Ne.symm equal]
  · intro k _ h
    simp [Ne.symm h]
  · simp

end FiniteCopyFlaggedReadout

namespace FiniteCopyFlaggedReadout
open scoped Matrix BigOperators ComplexOrder CStarAlgebra
variable {I M : Type*} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M] [Nonempty M]

def parentWeight (X : Matrix I I ℂ) (i j : I) : ℝ := Complex.normSq (X i j)
def parentPurity (X : Matrix I I ℂ) : ℝ := ∑ i, ∑ j, parentWeight X i j
def normalizedParent (X : Matrix I I ℂ) (i j : I) : ℝ := parentWeight X i j / parentPurity X
private def blockWeight (X : Matrix (I × M) (I × M) ℂ) (i j : I) : ℝ :=
  ∑ m, ∑ n, Complex.normSq (X (i,m) (j,n))

def flaggedProbability (X : Matrix (I × M) (I × M) ℂ) (i j : I) : ℝ :=
  blockWeight X i j / (∑ r, ∑ s, blockWeight X r s)

private def rootSum (w : M → ℝ) := ∑ m, Real.sqrt (w m)

private theorem rootSum_positive (w : M → ℝ) (positive : ∀ m, 0 < w m) : 0 < rootSum w :=
  Finset.sum_pos (fun m _ => Real.sqrt_pos.2 (positive m)) Finset.univ_nonempty

/-- Orthogonal flags and square-root branch probabilities realize the exact
normalized mixture of ordered-cell probabilities on every input. -/
theorem exact_flagged_mixture (p : M → Equiv.Perm I) (w : M → ℝ)
    (positive : ∀ m, 0 < w m) (mass : ∑ m, w m = 1) :
    ∃ Φ : CompletelyPositiveMap (CStarMatrix I I ℂ) (CStarMatrix (I × M) (I × M) ℂ),
      ∀ X : Matrix I I ℂ,
        let Y := CStarMatrix.ofMatrix.symm (Φ (CStarMatrix.ofMatrix X))
        Y.trace = X.trace ∧ ∀ i j, flaggedProbability Y i j =
          ∑ m, w m * normalizedParent X ((p m).symm i) ((p m).symm j) := by
  let q (m : M) := Real.sqrt (w m) / rootSum w
  let a (m : M) := Real.sqrt (q m)
  have root := rootSum_positive w positive
  have nonnegative (m : M) : 0 ≤ q m := div_nonneg (Real.sqrt_nonneg _) root.le
  have sq (m : M) : a m ^ 2 = q m := Real.sq_sqrt (nonnegative m)
  have totalq : (∑ m, q m) = 1 := by
    unfold q
    rw [← Finset.sum_div]
    exact div_self root.ne'
  obtain ⟨Φ, act⟩ := canonical_flagged_channel p a (by simpa only [sq] using totalq)
  refine ⟨Φ, fun X => ?_⟩
  let Y := CStarMatrix.ofMatrix.symm (Φ (CStarMatrix.ofMatrix X))
  have Y_entries (i j : I) (m n : M) : Y (i,m) (j,n) =
      if m = n then (q m : ℂ) * X ((p m).symm i) ((p m).symm j) else 0 := by
    simpa only [Y, sq] using act X i j m n
  have Y_trace : Y.trace = X.trace := by
    simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, Y_entries, ite_true]
    rw [Finset.sum_comm]
    conv_lhs =>
      enter [2,m]
      rw [← Finset.mul_sum, Equiv.sum_comp (p m).symm (fun i => X i i)]
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, totalq, Complex.ofReal_one, one_mul]
  have squares (m : M) : q m ^ 2 = w m / rootSum w ^ 2 := by
    unfold q
    rw [div_pow, Real.sq_sqrt (positive m).le]
  have Y_weight (i j : I) : blockWeight Y i j =
      (∑ m, w m * parentWeight X ((p m).symm i) ((p m).symm j)) / (rootSum w)^2 := by
    have row (m : M) : (∑ n, Complex.normSq (Y (i,m) (j,n))) =
        w m * parentWeight X ((p m).symm i) ((p m).symm j) / (rootSum w)^2 := by
      rw [Finset.sum_eq_single m]
      · rw [Y_entries, if_pos rfl, Complex.normSq_mul, Complex.normSq_ofReal, ← pow_two, squares]
        unfold parentWeight
        ring
      · intro n _ h
        rw [Y_entries, if_neg (Ne.symm h), map_zero]
      · simp
    unfold blockWeight
    simp_rw [row, ← Finset.sum_div]
  have Y_total : (∑ i, ∑ j, blockWeight Y i j) = parentPurity X / (rootSum w)^2 := by
    simp_rw [Y_weight, ← Finset.sum_div]
    congr 1
    have sums (m : M) : (∑ i, ∑ j, w m * parentWeight X ((p m).symm i) ((p m).symm j)) = w m * parentPurity X := by
      simp_rw [← Finset.mul_sum]
      rw [Equiv.sum_comp (p m).symm (fun i => ∑ j, parentWeight X i ((p m).symm j))]
      congr 1
      exact Finset.sum_congr rfl fun i _ =>
        Equiv.sum_comp (p m).symm (fun j => parentWeight X i j)
    let f (i j : I) (m : M) := w m * parentWeight X ((p m).symm i) ((p m).symm j)
    change (∑ i, ∑ j, ∑ m, f i j m) = _
    calc
      _ = ∑ i, ∑ m, ∑ j, f i j m := Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ m, ∑ i, ∑ j, f i j m := Finset.sum_comm
      _ = _ := by simp only [f, sums, ← Finset.sum_mul, mass, one_mul]

  refine ⟨Y_trace, fun i j => ?_⟩
  unfold flaggedProbability normalizedParent
  rw [Y_weight, Y_total, div_div_div_cancel_right₀ (pow_ne_zero _ root.ne')]
  symm
  simp_rw [← mul_div_assoc, ← Finset.sum_div]

end FiniteCopyFlaggedReadout
