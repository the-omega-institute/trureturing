/- GID: D5/S3/Analytic/Fourier/CauchyCompound/ScaledLegendre
   generality: G
   mirror-B: D5/B/S3/Analytic/Fourier/CauchyCompound/ScaledLegendre
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [D5/S3/Analytic/PolynomialL2Derivative, mathlib/module/Mathlib.RingTheory.Polynomial.ShiftedLegendre]
   utility: none
   digest: Centered degree products give the exact coefficients and kernel of the scaled shifted Legendre family. -/

import D5.S3.Analytic.PolynomialL2Derivative
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Scaled shifted Legendre family

The coefficient formula uses the midpoints `(j + 1/2) / k` and terminates in
degree `j`. The same shifted polynomial family gives the finite weighted
Gram kernel in the hard-edge coordinates of Books #10399, equations (4)–(5).
-/

noncomputable section

open Polynomial Finset
open scoped Interval
open D5.S3.Analytic.PolynomialL2Derivative (legendreC coeff_legendreC)

namespace D5.S3.Analytic.Fourier.CauchyCompound.ScaledLegendre

/-- The centered degree in the scaled coordinate. -/
def degreeMidpoint (k j : ℕ) : ℂ := ((j : ℂ) + 1 / 2) / k

/-- The coefficient of degree `n` in the midpoint product expansion. -/
def midpointCoeff (k j n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n / (n.factorial : ℂ) ^ 2 *
    ∏ l ∈ range n, (degreeMidpoint k j ^ 2 - degreeMidpoint k l ^ 2)

private theorem midpointCoeff_above_degree {k j n : ℕ} (h : j < n) :
    midpointCoeff k j n = 0 := by
  unfold midpointCoeff
  rw [Finset.prod_eq_zero (mem_range.mpr h) (sub_self _), mul_zero]

private theorem centered_prod {j n : ℕ} (hn : n ≤ j) :
    (∏ l ∈ range n, (((j : ℂ) - l) * (j + l + 1))) =
      (n.factorial : ℂ) ^ 2 * (j.choose n : ℂ) * ((j + n).choose j : ℂ) := by
  have hd : (∏ l ∈ range n, ((j : ℂ) - l)) = (j.descFactorial n : ℂ) := by
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    apply prod_congr rfl
    intro l hl
    rw [Nat.cast_sub (le_trans (mem_range.mp hl).le hn)]
  have ha : (∏ l ∈ range n, ((j : ℂ) + l + 1)) = ((j + 1).ascFactorial n : ℂ) := by
    rw [Nat.ascFactorial_eq_prod_range, Nat.cast_prod]
    apply prod_congr rfl
    intro l _
    push_cast
    ring
  have hs : (j + n).choose n = (j + n).choose j := by
    exact (Nat.choose_symm_add (a := j) (b := n)).symm
  rw [prod_mul_distrib, hd, ha, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.ascFactorial_eq_factorial_mul_choose, hs]
  push_cast
  ring

/-- All coefficients of the actual shifted Legendre polynomial after the scaling
`x ↦ x / k²` satisfy the midpoint product formula, including degrees above `j`. -/
theorem coeff_scaled_legendre (j n : ℕ) {k : ℕ} (hk : 0 < k) :
    ((legendreC j).comp (C (((k : ℂ) ^ 2)⁻¹) * X)).coeff n =
      midpointCoeff k j n := by
  rw [comp_C_mul_X_coeff, coeff_legendreC]
  by_cases hn : n ≤ j
  · have hk' : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    have hf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hfactor (l : ℕ) :
        degreeMidpoint k j ^ 2 - degreeMidpoint k l ^ 2 =
          (((j : ℂ) - l) * (j + l + 1)) * (((k : ℂ) ^ 2)⁻¹) := by
      unfold degreeMidpoint
      field_simp
      ring
    simp_rw [midpointCoeff, hfactor]
    rw [prod_mul_distrib, prod_const, card_range, centered_prod hn]
    field_simp
  · rw [midpointCoeff_above_degree (lt_of_not_ge hn), Nat.choose_eq_zero_of_lt (lt_of_not_ge hn)]
    simp

/-- Equation (5) as a finite evaluation identity over the entire complex plane. -/
theorem eval_scaled_legendre (j : ℕ) {k : ℕ} (hk : 0 < k) (x : ℂ) :
    (legendreC j).eval (x / (k : ℂ) ^ 2) =
      ∑ n ∈ range (j + 1), midpointCoeff k j n * x ^ n := by
  have hp : (legendreC j).comp (C (((k : ℂ) ^ 2)⁻¹) * X) =
      ∑ n ∈ range (j + 1), monomial n (midpointCoeff k j n) := by
    ext n
    rw [coeff_scaled_legendre j n hk, finsetSum_coeff]
    by_cases hn : n < j + 1
    · rw [sum_eq_single n]
      · simp
      · intro m _ hm
        simp [coeff_monomial, hm]
      · exact fun h => (h (mem_range.mpr hn)).elim
    · rw [midpointCoeff_above_degree (by omega)]
      symm
      apply sum_eq_zero
      intro m hm
      have hmn : m ≠ n := by
        rintro rfl
        exact hn (mem_range.mp hm)
      simp [coeff_monomial, hmn]
  simpa only [eval_comp, eval_mul, eval_C, eval_X, eval_finsetSum, eval_monomial,
    div_eq_mul_inv, mul_comm x] using
    congrArg (fun p : ℂ[X] => p.eval x) hp

/-- The weighted finite kernel of equation (4), with the exact frozen shifted family. -/
def scaledKernel (k : ℕ) (x y : ℂ) : ℂ :=
  ∑ j ∈ range k, ((2 * (j : ℂ) + 1) / (k : ℂ) ^ 2) *
    (legendreC j).eval (x / (k : ℂ) ^ 2) * (legendreC j).eval (y / (k : ℂ) ^ 2)

/-- The finite Gram kernel in centered degree coordinates, with midpoint weight
`2 q_j / k` for each occupied index. For real arguments the polynomial values are real. -/
theorem scaled_kernel_eq_midpoint (k : ℕ) (hk : 0 < k) (x y : ℂ) :
    scaledKernel k x y =
      ∑ j ∈ range k, (2 * degreeMidpoint k j / k) *
        (∑ n ∈ range (j + 1), midpointCoeff k j n * x ^ n) *
        (∑ n ∈ range (j + 1), midpointCoeff k j n * y ^ n) := by
  unfold scaledKernel
  apply sum_congr rfl
  intro j _
  rw [← eval_scaled_legendre j hk x, ← eval_scaled_legendre j hk y]
  have hk' : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  unfold degreeMidpoint
  field_simp

private theorem legendre_reflect (j : ℕ) (z : ℂ) :
    (legendreC j).eval (1 - z) = (-1 : ℂ) ^ j * (legendreC j).eval z := by
  have h := Polynomial.shiftedLegendre_eval_symm j (1 - z)
  simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, legendreC] using h

/-- The Gram matrix of the scaled modes on the interval of length `h`.
The endpoint convention is the interval integral `0..h`, which is zero at `h = 0`. -/
def scaledGram (k : ℕ) (h : ℝ) : Matrix (Fin k) (Fin k) ℂ :=
  fun i j =>
    (↑(Real.sqrt (2 * (i : ℝ) + 1) * Real.sqrt (2 * (j : ℝ) + 1)) / (k : ℂ) ^ 2) *
      ∫ x in 0..h,
        (legendreC i).eval ((x / (k : ℝ) ^ 2 : ℝ) : ℂ) *
          (legendreC j).eval ((x / (k : ℝ) ^ 2 : ℝ) : ℂ)

/-- The cut matrix in the unscaled coordinate equals the scaled Gram matrix after
conjugating by the diagonal signs `(-1)^j`. Here the cut ratio is `1 - h/k²`.
The identity also holds for the oriented interval integral at arbitrary real `h`. -/
theorem tail_gram_eq_scaled (k : ℕ) (h : ℝ) (i j : Fin k) :
    (↑(Real.sqrt (2 * (i : ℝ) + 1) * Real.sqrt (2 * (j : ℝ) + 1)) : ℂ) *
        (∫ r in 1 - h / (k : ℝ) ^ 2..1,
          (legendreC i).eval (r : ℂ) * (legendreC j).eval (r : ℂ)) =
      (-1 : ℂ) ^ (i.val + j.val) * scaledGram k h i j := by
  let f : ℝ → ℂ := fun r => (legendreC i).eval (r : ℂ) * (legendreC j).eval (r : ℂ)
  have reflect := intervalIntegral.integral_comp_sub_left
    (a := 0) (b := h / (k : ℝ) ^ 2) f 1
  rw [sub_zero] at reflect
  have scale := intervalIntegral.inv_smul_integral_comp_div
    (a := 0) (b := h) f ((k : ℝ) ^ 2)
  rw [zero_div] at scale
  have hs (x : ℝ) : f (1 - x) = (-1 : ℂ) ^ (i.val + j.val) * f x := by
    simp only [f, Complex.ofReal_sub, Complex.ofReal_one, legendre_reflect, pow_add]
    ring
  change _ * (∫ r in 1 - h / (k : ℝ) ^ 2..1, f r) = _
  rw [← reflect]
  simp_rw [hs]
  rw [intervalIntegral.integral_const_mul, ← scale]
  simp [scaledGram, f, Algebra.smul_def, div_eq_mul_inv]
  ring

end D5.S3.Analytic.Fourier.CauchyCompound.ScaledLegendre
