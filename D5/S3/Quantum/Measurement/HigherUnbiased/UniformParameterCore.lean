/- GID: D5/S3/Quantum/Measurement/HigherUnbiased/UniformParameterCore
   generality: G
   mirror-B: D5/B/S3/Quantum/Measurement/HigherUnbiased/UniformParameterCore
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: [mathlib/module/Mathlib.Topology.Order.IntermediateValue, mathlib/module/Mathlib.RingTheory.Polynomial.Bernstein, mathlib/module/Mathlib.LinearAlgebra.Matrix.PosDef]
   utility: none
   digest: Actual rational triple-outcome parameter branch, full ordered contrast covariance, and positive matrix Bernstein realization. -/

import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.RingTheory.Polynomial.Bernstein
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

set_option autoImplicit false

open scoped BigOperators
open Finset Polynomial

namespace D5.S3.Quantum.Measurement.HigherUnbiased.UniformParameterCore

noncomputable def outcome (v : ℝ) : ℝ := 32 / (v ^ 4 * (v ^ 2 + 6))

noncomputable def positiveRoot (v : ℝ) : ℝ := v ^ 2 * (v ^ 2 + 6) / 8

/-- The rational parameter satisfies the exact cubic of the triple selected-sum root. -/
theorem rational_cubic (v : ℝ) (hv : 0 < v) :
    positiveRoot v ^ 3 = 3 * positiveRoot v / outcome v + 2 / outcome v ^ 2 := by
  have hd : v ^ 4 * (v ^ 2 + 6) ≠ 0 := by positivity
  unfold positiveRoot outcome
  field_simp
  ring

theorem outcome_pos (v : ℝ) (hv : 0 < v) : 0 < outcome v := by
  unfold outcome
  positivity

theorem positiveRoot_pos (v : ℝ) (hv : 0 < v) : 0 < positiveRoot v := by
  unfold positiveRoot
  positivity

theorem endpoint_outcome_lt_five : outcome (49 / 50 : ℝ) < 5 := by
  norm_num [outcome]

/-- Every real outcome parameter at least five is represented by a strictly positive
parameter in the certified closed interval. -/
theorem exists_parameter (n : ℝ) (hn : 5 ≤ n) :
    ∃ v : ℝ, 0 < v ∧ v ≤ 49 / 50 ∧ outcome v = n := by
  let f : ℝ → ℝ := fun v => v ^ 4 * (v ^ 2 + 6)
  have hn0 : 0 < n := by linarith
  have hfc : Continuous f := by unfold f; fun_prop
  have ht : 32 / n ∈ Set.Icc (f 0) (f (49 / 50)) := by
    constructor
    · simp [f]; positivity
    · have h : 32 / n ≤ 32 / (5 : ℝ) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hn
      apply h.trans
      norm_num [f]
  obtain ⟨v, hv, heq⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 49 / 50)
    hfc.continuousOn ht
  have hv0 : 0 < v := by
    by_contra h
    have hz : v = 0 := le_antisymm (le_of_not_gt h) hv.1
    rw [hz] at heq
    simp [f] at heq
    have hp : 0 < 32 / n := by positivity
    linarith
  refine ⟨v, hv0, hv.2, ?_⟩
  unfold outcome
  change 32 / f v = n
  rw [heq]
  field_simp

/-- A positive solution of the cubic is unique. -/
theorem positive_cubic_unique (n a b : ℝ) (hn : 0 < n) (ha : 0 < a) (hb : 0 < b)
    (hA : a ^ 3 = 3 * a / n + 2 / n ^ 2)
    (hB : b ^ 3 = 3 * b / n + 2 / n ^ 2) : a = b := by
  have ha' : 3 / n < a ^ 2 := by
    have hh : a * (3 / n) < a * a ^ 2 := by
      rw [show a * a ^ 2 = a ^ 3 by ring, hA]
      have h0 : 0 < 2 / n ^ 2 := by positivity
      rw [show a * (3 / n) = 3 * a / n by ring]
      linarith
    by_contra! h
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_left h ha.le)) hh
  have hab : (a - b) * (a ^ 2 + a * b + b ^ 2 - 3 / n) = 0 := by
    calc
      _ = (a ^ 3 - 3 * a / n) - (b ^ 3 - 3 * b / n) := by ring
      _ = 0 := by rw [hA, hB]; ring
  have hp : 0 < a ^ 2 + a * b + b ^ 2 - 3 / n := by
    have hab' : 0 < a * b := mul_pos ha hb
    nlinarith [sq_nonneg b]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hab).resolve_right hp.ne')

/-- Exact ordered-pair contrast indicator; pairs with identical slots give zero. -/
noncomputable def contrast {n : ℕ} (i j b : Fin n) : ℝ :=
  (if i = b then 1 else 0) - (if j = b then 1 else 0)

/-- The double contrast covariance equals twice the dimension times the
Kronecker delta minus two, before dividing by the appropriate pair count. -/
theorem contrast_sum (n : ℕ) (b b' : Fin n) :
    ∑ i : Fin n, ∑ j : Fin n, contrast i j b * contrast i j b' =
      2 * (n : ℝ) * (if b = b' then 1 else 0) - 2 := by
  classical
  by_cases h : b = b'
  · subst b'
    simp only [contrast, sub_mul, mul_sub, Finset.sum_sub_distrib]
    simp
    ring
  · simp only [contrast, sub_mul, mul_sub, Finset.sum_sub_distrib]
    simp [h, Ne.symm h]
    ring

/-- Full permutation contrast kernel after its positive dimension weighting. -/
theorem contrast_kernel (n : ℕ) (hn : 1 < n) (b b' : Fin n) :
    (∑ i : Fin n, ∑ j : Fin n, contrast i j b * contrast i j b') / (2 * n) =
      (if b = b' then 1 else 0) - 1 / (n : ℝ) := by
  rw [contrast_sum]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  field_simp

/-- The diagonal ordered pair contributes zero, so the actual sum over
distinct ordered slots equals the unrestricted pair sum. -/
theorem contrast_distinct_sum (n : ℕ) (b b' : Fin n) :
    (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, contrast i j b * contrast i j b') =
      ∑ i : Fin n, ∑ j : Fin n, contrast i j b * contrast i j b' := by
  classical
  apply Finset.sum_congr rfl
  intro i _
  simp [contrast]

/-- Averaging over distinct ordered slots with its actual cardinality, and
multiplying by the standard-sector weight, gives precisely the full-outcome
contrast kernel used in the SOS proof. -/
theorem distinct_pair_average_kernel (n : ℕ) (hn : 1 < n) (b b' : Fin n) :
    ((n : ℝ) - 1) / 2 *
      ((∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, contrast i j b * contrast i j b') /
        ((n : ℝ) * ((n : ℝ) - 1))) =
      (if b = b' then 1 else 0) - 1 / (n : ℝ) := by
  rw [contrast_distinct_sum]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have h : (1 : ℝ) < n := by exact_mod_cast hn
    linarith
  calc
    _ = (∑ i : Fin n, ∑ j : Fin n, contrast i j b * contrast i j b') / (2 * n) := by
      field_simp
    _ = _ := contrast_kernel n hn b b'

/-- Nonnegative finite weights of total mass one preserve strict positive
definiteness of actual real matrices. -/
theorem weighted_posDef {ι m : Type*} [Fintype m] [DecidableEq m]
    (s : Finset ι) (w : ι → ℝ) (A : ι → Matrix m m ℝ)
    (hw : ∀ j ∈ s, 0 ≤ w j) (hmass : ∑ j ∈ s, w j = 1)
    (hA : ∀ j ∈ s, (A j).PosDef) :
    (∑ j ∈ s, w j • A j).PosDef := by
  classical
  have hpos : ∃ j ∈ s, 0 < w j := by
    by_contra h
    push Not at h
    have hz : ∑ j ∈ s, w j = 0 :=
      Finset.sum_eq_zero fun j hj => le_antisymm (h j hj) (hw j hj)
    linarith
  obtain ⟨j, hj, hjpos⟩ := hpos
  have he : (∑ i ∈ s.erase j, w i • A i).PosSemidef := by
    apply Matrix.posSemidef_sum
    intro i hi
    exact (hA i (Finset.mem_of_mem_erase hi)).posSemidef.smul (hw i (Finset.mem_of_mem_erase hi))
  rw [← Finset.sum_erase_add _ _ hj]
  exact Matrix.PosDef.posSemidef_add he ((hA j hj).smul hjpos)

/-- Actual Bernstein weights on the closed unit interval. -/
noncomputable def bernsteinWeight (D i : ℕ) (t : ℝ) : ℝ :=
  (D.choose i : ℝ) * t ^ i * (1 - t) ^ (D - i)

theorem bernsteinWeight_nonneg (D i : ℕ) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    0 ≤ bernsteinWeight D i t := by
  unfold bernsteinWeight
  positivity

theorem bernsteinWeight_sum (D : ℕ) (t : ℝ) :
    ∑ i ∈ Finset.range (D + 1), bernsteinWeight D i t = 1 := by
  have h := congrArg (Polynomial.eval t) (bernsteinPolynomial.sum ℝ D)
  simpa only [eval_finsetSum, bernsteinPolynomial, eval_mul, eval_pow, eval_natCast,
    eval_X, eval_sub, eval_one, bernsteinWeight] using h

/-- Literal matrix Bernstein realization is positive definite on the full
closed interval once every coefficient matrix is positive definite. -/
theorem bernstein_matrix_posDef {m : Type*} [Fintype m] [DecidableEq m]
    (D : ℕ) (A : ℕ → Matrix m m ℝ) (t : ℝ)
    (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (hA : ∀ i ∈ Finset.range (D + 1), (A i).PosDef) :
    (∑ i ∈ Finset.range (D + 1), bernsteinWeight D i t • A i).PosDef := by
  apply weighted_posDef
  · intro i _; exact bernsteinWeight_nonneg D i t h0 h1
  · exact bernsteinWeight_sum D t
  · exact hA

/-- Positive scalar Bernstein coefficients give a strictly positive denominator
on the entire closed interval. -/
theorem bernstein_denominator_pos (D : ℕ) (a : ℕ → ℝ) (t : ℝ)
    (h0 : 0 ≤ t) (h1 : t ≤ 1) (ha : ∀ i ∈ Finset.range (D + 1), 0 < a i) :
    0 < ∑ i ∈ Finset.range (D + 1), bernsteinWeight D i t * a i := by
  have hp : ∃ i ∈ Finset.range (D + 1), 0 < bernsteinWeight D i t := by
    by_contra h
    push Not at h
    have hz : ∑ i ∈ Finset.range (D + 1), bernsteinWeight D i t = 0 :=
      Finset.sum_eq_zero fun i hi =>
        le_antisymm (h i hi) (bernsteinWeight_nonneg D i t h0 h1)
    have hm := bernsteinWeight_sum D t
    linarith
  obtain ⟨i, hi, hip⟩ := hp
  refine Finset.sum_pos' (fun j hj => mul_nonneg (bernsteinWeight_nonneg D j t h0 h1)
    (ha j hj).le) ⟨i, hi, mul_pos hip (ha i hi)⟩

/-- Congruence of the positive Bernstein matrix, divided by a positive scalar
Bernstein denominator, is positive semidefinite; no invertibility hypothesis
on the congruence is needed. -/
theorem bernstein_rational_congruence_posSemidef {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (D : ℕ) (A : ℕ → Matrix m m ℝ) (a : ℕ → ℝ) (S : Matrix n m ℝ)
    (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (hA : ∀ i ∈ Finset.range (D + 1), (A i).PosDef)
    (ha : ∀ i ∈ Finset.range (D + 1), 0 < a i) :
    (((∑ i ∈ Finset.range (D + 1), bernsteinWeight D i t * a i)⁻¹ : ℝ) •
      (S * (∑ i ∈ Finset.range (D + 1), bernsteinWeight D i t • A i) * S.transpose)).PosSemidef := by
  have hM := (bernstein_matrix_posDef D A t h0 h1 hA).posSemidef
  have hS := hM.mul_mul_conjTranspose_same S
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hS
  exact hS.smul (inv_nonneg.mpr (bernstein_denominator_pos D a t h0 h1 ha).le)

end D5.S3.Quantum.Measurement.HigherUnbiased.UniformParameterCore
