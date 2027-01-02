/- GID: D5/S3/Quantum/Measurement/HigherUnbiased/PaddedSchurPolynomial
   generality: G
   mirror-B: D5/B/S3/Quantum/Measurement/HigherUnbiased/PaddedSchurPolynomial
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: [mathlib/module/Mathlib.Algebra.Polynomial.Derivative, mathlib/module/Mathlib.Data.Nat.Choose.Basic, mathlib/module/Mathlib.Data.Nat.Factorial.Basic]
   utility: none
   digest: Literal padded spectral polynomial Schur and cycle recurrences, real evaluation and final trace-product contradiction/equality core. -/

import D5.S3.Quantum.Measurement.HigherUnbiased.StructuralCore
import D5.S3.Quantum.Measurement.HigherUnbiased.SchurScalarRecursion
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped BigOperators
open Finset Polynomial
noncomputable section
namespace D5.S3.Quantum.Measurement.HigherUnbiased.PaddedSchurPolynomial
open D5.S3.Quantum.Measurement.HigherUnbiased.StructuralCore

def coeff (n m j : ℕ) : ℚ :=
  (-1:ℚ)^j * (m.choose j:ℚ) * (n.descFactorial j:ℚ) / (n:ℚ)^j

theorem descFactorial_cast_succ (n j : ℕ) :
    (n.descFactorial (j+1) : ℚ) = ((n:ℚ) - (j:ℚ)) * (n.descFactorial j:ℚ) := by
  by_cases h : j ≤ n
  · rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub h]
  · have hj : n < j := by omega
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr hj,
      Nat.descFactorial_eq_zero_iff_lt.mpr (show n < j+1 by omega)]
    simp

theorem coeff_zero (n m : ℕ) : coeff n m 0 = 1 := by simp [coeff]

theorem coeff_past_degree (n m : ℕ) : coeff n m (m+1) = 0 := by
  simp [coeff]

theorem coeff_step (n m j : ℕ) (hn : n ≠ 0) :
    coeff n (m+1) (j+1) =
      coeff n m (j+1) - (((n:ℚ) - (j:ℚ))/(n:ℚ)) * coeff n m j := by
  have hnq : (n:ℚ) ≠ 0 := by exact_mod_cast hn
  unfold coeff
  rw [Nat.choose_succ_succ', Nat.cast_add, descFactorial_cast_succ]
  simp only [pow_succ]
  field_simp
  ring

theorem padded_sum (n m : ℕ) :
    paddedCentered n m = ∑ j ∈ range (m+1), C (coeff n m j) * (X+1)^(m-j) := by
  rfl

theorem padded_shift_sum (n m : ℕ) :
    (∑ j ∈ range (m+1), C (coeff n m (j+1)) * (X+1)^(m-j)) + (X+1)^(m+1) =
      (X+1)*paddedCentered n m := by
  rw [Finset.sum_range_succ, coeff_past_degree, C_0, zero_mul, add_zero, padded_sum]
  rw [Finset.sum_range_succ', coeff_zero, C_1, Nat.sub_zero, one_mul, mul_add, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    have hjm : j<m := Finset.mem_range.mp hj
    rw [show m-j = (m-(j+1))+1 by omega, pow_succ]
    ring
  · rw [pow_succ]
    ring

theorem padded_succ_sum (n m : ℕ) (hn : n ≠ 0) :
    paddedCentered n (m+1) =
      (X+1) * paddedCentered n m -
        ∑ j ∈ range (m+1), C ((((n:ℚ) - (j:ℚ))/(n:ℚ)) * coeff n m j) * (X+1)^(m-j) := by
  rw [padded_sum, Finset.sum_range_succ', coeff_zero, C_1, Nat.sub_zero, one_mul]
  simp only [coeff_step n m _ hn, C_sub, sub_mul, Nat.add_sub_add_right, Finset.sum_sub_distrib]
  rw [← padded_shift_sum n m]
  abel

theorem padded_mul_deriv (n m : ℕ) :
    (X+1) * (paddedCentered n m).derivative =
      ∑ j ∈ range (m+1), C (((m-j:ℕ):ℚ) * coeff n m j) * (X+1)^(m-j) := by
  rw [padded_sum, Polynomial.derivative_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hjm : j≤m := by have := Finset.mem_range.mp hj; omega
  by_cases h : j=m
  · subst j; simp
  · have hlt : j<m := by omega
    have hh : m-j = (m-j-1)+1 := by omega
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_pow,
      Polynomial.derivative_add, Polynomial.derivative_X, Polynomial.derivative_one, add_zero,
      mul_one]
    rw [show (m-j:ℕ) = (m-j-1)+1 by omega, pow_succ]
    simp only [Nat.add_sub_cancel_right]
    rw [← mul_assoc (C (coeff n m j)) (C ((m-j-1+1:ℕ):ℚ)), ← Polynomial.C_mul]
    rw [mul_comm (coeff n m j)]
    ring

theorem padded_linear_derivative (n m : ℕ) (hn : n ≠ 0) :
    paddedCentered n (m+1) =
      (X+C ((m:ℚ)/(n:ℚ))) * paddedCentered n m -
        C (1/(n:ℚ)) * ((X+1) * (paddedCentered n m).derivative) := by
  rw [padded_succ_sum n m hn, padded_mul_deriv, padded_sum]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  have hjm : j≤m := by have := Finset.mem_range.mp hj; omega
  have hnq : (n:ℚ) ≠ 0 := by exact_mod_cast hn
  rw [Nat.cast_sub hjm]
  have hcoef : ((n:ℚ)-j)/n * coeff n m j =
      (1-(m:ℚ)/n) * coeff n m j + (1/(n:ℚ))*((m:ℚ)-j)*coeff n m j := by
    field_simp
    ring
  rw [hcoef, C_add, C_mul, C_mul, C_mul, C_mul]
  rw [show (C (1-(m:ℚ)/n) : ℚ[X])=1-C ((m:ℚ)/n) by simp]
  ring

/-- Literal three-term Schur recursion of the protected padded μ polynomial,
including the m>n zero-padding regime. -/
theorem padded_schur_recurrence (n m : ℕ) (hn : n ≠ 0) :
    paddedCentered n (m+2) =
      (X+C ((m+1:ℕ)/(n:ℚ))) * paddedCentered n (m+1) -
        C ((m+1:ℕ)/(n:ℚ)) * ((X+1) * paddedCentered n m) := by
  rw [padded_linear_derivative n (m+1) hn, paddedCentered_appell]
  have hc : C (1/(n:ℚ)) * C ((m:ℚ)+1) = C ((m+1:ℕ)/(n:ℚ)) := by
    rw [← Polynomial.C_mul]
    congr 1
    push_cast
    ring
  rw [← hc]
  ring

theorem padded_zero (n : ℕ) : paddedCentered n 0 = 1 := by
  simp [paddedCentered]

theorem padded_one (n : ℕ) (hn : n ≠ 0) : paddedCentered n 1 = X := by
  rw [padded_linear_derivative n 0 hn, padded_zero]
  simp

/-- Finite simple-cycle scalar tail, with the exact falling-factorial weights. -/
def cycleTail (n m : ℕ) : ℚ[X] :=
  ∑ j ∈ range m, C ((m.descFactorial (j+1):ℚ)/(n:ℚ)^(j+1)) *
    paddedCentered n (m-j-1)

theorem cycleTail_zero (n : ℕ) : cycleTail n 0 = 0 := by simp [cycleTail]

theorem cycleTail_succ (n m : ℕ) (hn : n ≠ 0) :
    cycleTail n (m+1) =
      C ((m+1:ℕ)/(n:ℚ)) * (paddedCentered n m + cycleTail n m) := by
  rw [cycleTail, Finset.sum_range_succ']
  simp only [Nat.succ_descFactorial_succ, Nat.descFactorial_zero, Nat.mul_one,
    Nat.cast_mul, Nat.sub_zero, Nat.add_sub_cancel, zero_add, pow_one]
  rw [mul_add, cycleTail, Finset.mul_sum, add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [← mul_assoc, ← C_mul, show m+1-(j+1)-1=m-j-1 by omega]
  have hnq : (n:ℚ) ≠ 0 := by exact_mod_cast hn
  congr 2
  rw [pow_succ]
  field_simp

/-- Literal all-order cycle recurrence required for the equality/path isolation,
not a finite-order coefficient check. -/
theorem padded_cycle_recurrence (n m : ℕ) (hn : n ≠ 0) :
    paddedCentered n (m+1) = X * paddedCentered n m - cycleTail n m := by
  induction m with
  | zero => simp [padded_one n hn, padded_zero, cycleTail_zero]
  | succ m ih =>
    have ht : cycleTail n m = X * paddedCentered n m - paddedCentered n (m+1) := by
      rw [ih]; ring
    rw [cycleTail_succ n m hn, ht, padded_schur_recurrence n m hn]
    ring

/-- Real evaluation of the protected literal padded polynomial, not an
arbitrary abstract recurrence. -/
def pVal (n : ℕ) (x : ℝ) (m : ℕ) : ℝ :=
  (paddedCentered n m).eval₂ (Rat.castHom ℝ) x

theorem pVal_formal (n : ℕ) (x : ℝ) (hn : n ≠ 0) :
    D5.S3.Quantum.Measurement.HigherUnbiased.SchurScalarRecursion.Formal
      (1/(n:ℝ)) x (pVal n x) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [pVal, padded_zero]
  · simp [pVal, padded_one n hn]
  · intro m
    unfold pVal
    rw [padded_schur_recurrence n m hn]
    simp [Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_mul]
    ring

/-- The actual literal polynomial closes the strict-final-Schur contradiction
once its positive proper evaluations and final root are supplied. -/
theorem padded_final_denominator_nonpositive (n K : ℕ) (x : ℝ) (F : ℕ → ℝ)
    (hn : n ≠ 0) (hx : 0 < x+1)
    (hp : ∀ m < K+1, 0 < pVal n x m) (hz : pVal n x (K+1) = 0)
    (h0 : F 0 = 0)
    (hd : ∀ m, m+1 < K+1 → 0 <
      D5.S3.Quantum.Measurement.HigherUnbiased.SchurScalarRecursion.denom (1/(n:ℝ)) x F m)
    (hs : ∀ m, m+1 < K+1 → (m+1 : ℕ) * (1/(n:ℝ)) /
      D5.S3.Quantum.Measurement.HigherUnbiased.SchurScalarRecursion.denom (1/(n:ℝ)) x F m ≤
        F (m+1)) :
    D5.S3.Quantum.Measurement.HigherUnbiased.SchurScalarRecursion.denom (1/(n:ℝ)) x F K ≤ 0 := by
  have hnpos : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  exact D5.S3.Quantum.Measurement.HigherUnbiased.SchurScalarRecursion.final_denominator_nonpositive
    (1/(n:ℝ)) x (pVal n x) F K (by positivity) hx (pVal_formal n x hn) hp hz h0 hd hs

/-- The actual padded polynomial fixes every scalar diagonal comparison under
equality in the final Schur trace. -/
theorem padded_final_trace_equality (n K : ℕ) (x : ℝ) (F : ℕ → ℝ)
    (hn : n ≠ 0) (hx : 0 < x+1)
    (hp : ∀ m < K+1, 0 < pVal n x m) (hz : pVal n x (K+1) = 0)
    (h0 : F 0 = 0)
    (hd : ∀ m, m+1 < K+1 → 0 <
      D5.S3.Quantum.Measurement.HigherUnbiased.SchurScalarRecursion.denom (1/(n:ℝ)) x F m)
    (hs : ∀ m, m+1 < K+1 → (m+1 : ℕ) * (1/(n:ℝ)) /
      D5.S3.Quantum.Measurement.HigherUnbiased.SchurScalarRecursion.denom (1/(n:ℝ)) x F m ≤
        F (m+1))
    (he : 0 ≤ D5.S3.Quantum.Measurement.HigherUnbiased.SchurScalarRecursion.denom (1/(n:ℝ)) x F K) :
    ∀ m ≤ K, F m =
      D5.S3.Quantum.Measurement.HigherUnbiased.SchurScalarRecursion.target (1/(n:ℝ)) (pVal n x) m := by
  have hnpos : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  exact D5.S3.Quantum.Measurement.HigherUnbiased.SchurScalarRecursion.final_trace_equality
    (1/(n:ℝ)) x (pVal n x) F K (by positivity) hx (pVal_formal n x hn) hp hz h0 hd hs he

/-- The literal padded target and actual trace-product input together give
the final nonpositive denominator; the positive proper values are explicit. -/
theorem padded_final_from_trace_product (n K : ℕ) (x : ℝ) (F : ℕ → ℝ)
    (hn : n ≠ 0) (hx : 0 < x+1)
    (hp : ∀ m < K+1, 0 < pVal n x m) (hz : pVal n x (K+1) = 0)
    (h0 : F 0 = 0)
    (hd : ∀ m, m+1 < K+1 → 0 <
      D5.S3.Quantum.Measurement.HigherUnbiased.SchurScalarRecursion.denom (1/(n:ℝ)) x F m)
    (hc : ∀ m, m+1 < K+1 → (1/(n:ℝ))^2 ≤
      ((1/(n:ℝ)) *
        D5.S3.Quantum.Measurement.HigherUnbiased.SchurScalarRecursion.denom (1/(n:ℝ)) x F m) *
        (F (m+1)/(m+1:ℕ))) :
    D5.S3.Quantum.Measurement.HigherUnbiased.SchurScalarRecursion.denom (1/(n:ℝ)) x F K ≤ 0 := by
  have hnpos : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  apply padded_final_denominator_nonpositive n K x F hn hx hp hz h0 hd
  intro m hm
  exact D5.S3.Quantum.Measurement.HigherUnbiased.SchurScalarRecursion.step_from_trace_product
    (1/(n:ℝ)) x F m (by positivity) (hd m hm) (hc m hm)

end D5.S3.Quantum.Measurement.HigherUnbiased.PaddedSchurPolynomial
