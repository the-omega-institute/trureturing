/- GID: D5/S3/Quantum/Measurement/HigherUnbiased/SchurTraceCore
   generality: G
   mirror-B: D5/B/S3/Quantum/Measurement/HigherUnbiased/SchurTraceCore
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.Matrix.Trace, mathlib/module/Mathlib.LinearAlgebra.Matrix.ConjTranspose, mathlib/module/Mathlib.Algebra.Order.BigOperators.Ring.Finset]
   utility: none
   digest: Literal complete-projection Schur trace averaging, rectangular Gram resolvent trace and weighted inverse-trace Cauchy equality. -/

import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped BigOperators
open Finset Matrix Polynomial
noncomputable section
namespace D5.S3.Quantum.Measurement.HigherUnbiased.SchurTraceCore

/-- The inverse trace of a complete projection family compresses an arbitrary
rectangular Schur term with exactly the physical trace, not a rank weight. -/
theorem schur_trace_sum {ι d r : Type} [Fintype ι] [Fintype d] [Fintype r]
    [DecidableEq d] [DecidableEq r]
    (P : ι → Matrix d d ℂ) (V : Matrix d r ℂ) (R : Matrix r r ℂ) (x : ℂ)
    (hP : ∑ a, P a = 1)
    (hid : ∀ a, P a * P a = P a) :
    (∑ a, Matrix.trace (x • P a - P a * (V * R * V.conjTranspose) * P a)) =
      x * (Fintype.card d : ℂ) - Matrix.trace ((V.conjTranspose * V) * R) := by
  have hcycle (a : ι) :
      Matrix.trace (P a * (V * R * V.conjTranspose) * P a) =
        Matrix.trace (P a * (V * R * V.conjTranspose)) := by
    rw [Matrix.trace_mul_comm (P a * (V * R * V.conjTranspose)) (P a), ← mul_assoc, hid a]
  simp only [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, hcycle]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Matrix.trace_sum, hP,
    Matrix.trace_one, ← Matrix.trace_sum, ← Finset.sum_mul, hP, one_mul]
  rw [Matrix.trace_mul_comm (V * R) V.conjTranspose, ← Matrix.mul_assoc]

/-- The exact matrix identity GR=(x+1)R-I converts the Schur trace
to the scalar dimension-normalized recurrence. -/
theorem gram_resolvent_trace {d r : Type} [Fintype d] [Fintype r] [DecidableEq r]
    (V : Matrix d r ℂ) (R : Matrix r r ℂ) (x : ℂ)
    (h : ((x+1) • (1 : Matrix r r ℂ) - V.conjTranspose * V) * R = 1) :
    Matrix.trace ((V.conjTranspose * V) * R) =
      (x+1) * Matrix.trace R - (Fintype.card r : ℂ) := by
  have h' := congrArg Matrix.trace h
  simp only [sub_mul, smul_mul_assoc, one_mul, Matrix.trace_sub, Matrix.trace_smul,
    smul_eq_mul, Matrix.trace_one] at h'
  linear_combination -h'

/-- Weighted finite trace Cauchy inequality, including zero weights. -/
theorem weighted_inverse_cauchy {ι : Type} [Fintype ι]
    (w t : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (ht : ∀ i, 0 < t i) :
    (∑ i, w i)^2 ≤ (∑ i, w i * t i) * (∑ i, w i / t i) := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := w) (f := fun i => w i * t i) (g := fun i => w i / t i)
  · intro i _
    exact mul_nonneg (hw i) (ht i).le
  · intro i _
    exact div_nonneg (hw i) (ht i).le
  · intro i _
    have h : w i ^ 2 = (w i * t i) * (w i / t i) := by
      field_simp [(ht i).ne']
    exact h.le

/-- Pairwise square identity gives the exact equality case for nonzero weights. -/
theorem weighted_cauchy_square_identity {ι : Type} [Fintype ι]
    (w t : ι → ℝ) (ht : ∀ i, 0 < t i) :
    (∑ i, ∑ j, w i * w j * (t i - t j)^2 / (t i * t j)) =
      2 * ((∑ i, w i * t i) * (∑ i, w i / t i) - (∑ i, w i)^2) := by
  have hterm (i j : ι) :
      w i * w j * (t i - t j)^2 / (t i * t j) =
        (w i * t i) * (w j / t j) + (w i / t i) * (w j * t j) - 2 * w i * w j := by
    field_simp [(ht i).ne', (ht j).ne']
    ring
  have h1 : (∑ i, ∑ j, (w i * t i) * (w j / t j)) =
      (∑ i, w i * t i) * (∑ j, w j / t j) := by
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul]
  have h2 : (∑ i, ∑ j, (w i / t i) * (w j * t j)) =
      (∑ i, w i / t i) * (∑ j, w j * t j) := by
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul]
  have h3 : (∑ i, ∑ j, 2 * w i * w j) = 2 * (∑ i, w i) * (∑ j, w j) := by
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
  simp only [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, h1, h2, h3]
  ring

theorem weighted_cauchy_equal_value {ι : Type} [Fintype ι]
    (w t : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (ht : ∀ i, 0 < t i)
    (heq : (∑ i, w i)^2 = (∑ i, w i * t i) * (∑ i, w i / t i))
    (i j : ι) (hi : 0 < w i) (hj : 0 < w j) :
    t i = t j := by
  have hz : (∑ i, ∑ j, w i * w j * (t i - t j)^2 / (t i * t j)) = 0 := by
    rw [weighted_cauchy_square_identity w t ht, ← heq]
    ring
  have hn (i j : ι) : 0 ≤ w i * w j * (t i - t j)^2 / (t i * t j) := by
    exact div_nonneg (mul_nonneg (mul_nonneg (hw i) (hw j)) (sq_nonneg _))
      (mul_nonneg (ht i).le (ht j).le)
  have hs := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
    Finset.sum_nonneg (fun j _ => hn i j))).mp hz i (Finset.mem_univ i)
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hn i j)).mp hs j (Finset.mem_univ j)
  have hmul : w i * w j * (t i - t j)^2 = 0 := (div_eq_zero_iff.mp hzero).resolve_right
    (mul_pos (ht i) (ht j)).ne'
  have hsq : (t i - t j)^2 = 0 := (mul_eq_zero.mp hmul).resolve_left (mul_pos hi hj).ne'
  nlinarith [sq_nonneg (t i - t j)]

theorem weighted_equal_constant {ι : Type} [Fintype ι]
    (w t : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (ht : ∀ i, 0 < t i)
    (heq : (∑ i, w i)^2 = (∑ i, w i * t i) * (∑ i, w i / t i))
    (i : ι) (hi : 0 < w i) :
    t i = (∑ j, w j * t j) / (∑ j, w j) := by
  classical
  have hs : 0 < ∑ j, w j := Finset.sum_pos' (fun j _ => hw j) ⟨i, Finset.mem_univ i, hi⟩
  have he : (∑ j, w j * t j) = (∑ j, w j) * t i := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : w j = 0
    · simp [hj]
    · rw [weighted_cauchy_equal_value w t hw ht heq j i
        (lt_of_le_of_ne (hw j) (Ne.symm hj)) hi]
  rw [he]
  field_simp

end D5.S3.Quantum.Measurement.HigherUnbiased.SchurTraceCore
