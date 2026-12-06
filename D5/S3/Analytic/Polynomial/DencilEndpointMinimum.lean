/- GID: D5/S3/Analytic/Polynomial/DencilEndpointMinimum
   generality: P
   mirror-B: D5/B/S3/Analytic/Polynomial/DencilEndpointMinimum
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Cubic and terminating parameter boundary cases of Dencil's endpoint minimum. -/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dencil's endpoint minimum

The coefficients, signed lag correlation and sign polynomial are those of Dencil,
*Boundary modulus monotonicity and sharp parameter classification for terminating
hypergeometric polynomials*, [arXiv:2612.04540v1](https://arxiv.org/abs/2612.04540v1),
Sections 19 and 24.
-/

open Finset Polynomial
open scoped BigOperators

namespace D5.S3.Analytic.Polynomial.DencilEndpointMinimum

@[expose] public noncomputable section

/-- The coefficient of degree `j` in the terminating `₂F₁(-α, -n; 1-α-n; z)`. -/
def coeff (α : ℝ) (n j : ℕ) : ℝ :=
  (ascPochhammer ℝ j).eval (-α) * (ascPochhammer ℝ j).eval (-(n : ℝ)) /
    ((ascPochhammer ℝ j).eval (1 - α - n) * (j.factorial : ℝ))

/-- The hypergeometric denominator is nonzero throughout its terminating range. -/
private theorem denominator_ne_zero {α : ℝ} {n j : ℕ} (hα : 1 < α) (hj : j ≤ n) :
    (ascPochhammer ℝ j).eval (1 - α - n) * (j.factorial : ℝ) ≠ 0 := by
  refine mul_ne_zero ?_ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))
  intro h
  obtain ⟨k, hk, hkα⟩ := (ascPochhammer_eval_eq_zero_iff j _).mp h
  have hkn : (k : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le hk hj)
  linarith

/-- The signed lag correlation over indices `1 ≤ j ≤ n-k`. -/
def beta (α : ℝ) (n k : ℕ) : ℝ :=
  -(∑ j ∈ range (n - k), coeff α n (j + 1) * coeff α n (j + 1 + k))

/-- The sign polynomial, with lag `k+1` multiplying `U_k`. -/
def Q (α : ℝ) (n : ℕ) : ℝ[X] :=
  ∑ k ∈ range (n - 1),
    C (((k : ℝ) + 1) * beta α n (k + 1)) * Polynomial.Chebyshev.U ℝ (k : ℤ)

/-- Dencil, Conjecture 24.1. -/
def conjecture : Prop :=
  ∀ (n : ℕ) (α x : ℝ), Odd n → 3 ≤ n → 1 < α → α ≤ 2 →
    -1 ≤ x → x ≤ 1 → (Q α n).eval (-1) ≤ (Q α n).eval x

/-- Termination at degree `n`. -/
theorem coeff_eq_zero_of_lt {α : ℝ} {n j : ℕ} (h : n < j) : coeff α n j = 0 := by
  simp [coeff, ascPochhammer_eval_neg_coe_nat_of_lt h]

/-- The coefficient recurrence, with its nonzero denominators on the terminating range. -/
theorem coeff_succ (α : ℝ) (n j : ℕ) :
    coeff α n (j + 1) =
      coeff α n j * (((j : ℝ) - α) * ((j : ℝ) - n) /
        (((j : ℝ) + 1) * ((j : ℝ) + 1 - α - n))) := by
  unfold coeff
  rw [show j + 1 = j.succ by rfl, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  simp only [Nat.succ_eq_add_one, ascPochhammer_succ_eval]
  rw [div_mul_div_comm]
  congr 1 <;> ring

/-- The first coefficient is the negative normalizer in Section 19. -/
theorem coeff_one (α : ℝ) (n : ℕ) : coeff α n 1 = -(α * n) / (α + n - 1) := by
  simp only [coeff, ascPochhammer_succ_eval, ascPochhammer_zero, eval_one,
    Nat.cast_zero, add_zero, one_mul, Nat.factorial_one, Nat.cast_one, mul_one]
  rw [show (1 : ℝ) - α - n = -(α + n - 1) by ring, div_neg]
  ring

private theorem coeff_three_cubic {α : ℝ} (hα : 1 < α) :
    coeff α 3 3 = (α - 1) * (2 - α) / ((α + 1) * (α + 2)) := by
  have ha : α ≠ 0 := by linarith
  have ha1 : α + 1 ≠ 0 := by linarith
  have ha2 : α + 2 ≠ 0 := by linarith
  rw [coeff_succ α 3 2, coeff_succ α 3 1, coeff_one]
  norm_num
  rw [show α + 3 - 1 = α + 2 by ring,
    show 2 - α - 3 = -(α + 1) by ring]
  field_simp [ha, ha1, ha2]
  ring

/-- The exact endpoint difference in degree three. -/
theorem cubic_difference {α : ℝ} (hα : 1 < α) (x : ℝ) :
    (Q α 3).eval x - (Q α 3).eval (-1) =
      (12 * α * (α - 1) * (2 - α) / ((α + 1) * (α + 2)^2)) * (x + 1) := by
  have ha1 : α + 1 ≠ 0 := by linarith
  have ha2 : α + 2 ≠ 0 := by linarith
  norm_num [Q, Finset.sum_range_succ, eval_add, eval_mul, eval_C,
    Polynomial.Chebyshev.U_zero, Polynomial.Chebyshev.U_one]
  have hbeta : beta α 3 2 = -(coeff α 3 1 * coeff α 3 3) := by
    simp [beta]
  rw [hbeta, coeff_one, coeff_three_cubic hα]
  norm_num
  rw [show α + 3 - 1 = α + 2 by ring]
  field_simp [ha1, ha2]
  ring

/-- The endpoint is a minimum in degree three. -/
theorem cubic_endpoint_minimum {α x : ℝ} (hα : 1 < α) (hα₂ : α ≤ 2) (hx : -1 ≤ x) :
    (Q α 3).eval (-1) ≤ (Q α 3).eval x := by
  apply sub_nonneg.mp
  rw [cubic_difference hα]
  have hα₀ : 0 < α := by linarith
  have hα₁ : 0 ≤ α - 1 := sub_nonneg.mpr hα.le
  have hα₂' : 0 ≤ 2 - α := sub_nonneg.mpr hα₂
  have hx' : 0 ≤ x + 1 := by linarith
  positivity

private theorem coeff_two_param_two {n : ℕ} (hn : 2 ≤ n) :
    coeff 2 n 2 = ((n : ℝ) - 1) / ((n : ℝ) + 1) := by
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn₀ : (n : ℝ) ≠ 0 := by linarith
  have hn₁ : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [coeff_succ 2 n 1, coeff_one]
  norm_num
  rw [show (2 : ℝ) + n - 1 = n + 1 by ring]
  field_simp [hn₀, hn₁]

private theorem coeff_param_two_eq_zero {n j : ℕ} (hj : 2 < j) :
    coeff 2 n j = 0 := by
  have h : (ascPochhammer ℝ j).eval (-2) = 0 :=
    ascPochhammer_eval_neg_coe_nat_of_lt (R := ℝ) hj
  simp only [coeff, h, zero_mul, zero_div]

private theorem beta_param_two_eq_zero {n k : ℕ} (hk : 2 ≤ k) : beta 2 n k = 0 := by
  unfold beta
  rw [Finset.sum_eq_zero]
  · exact neg_zero
  · intro j _
    rw [coeff_param_two_eq_zero (show 2 < j + 1 + k by omega), mul_zero]

private theorem beta_one_param_two {n : ℕ} (hn : 2 ≤ n) :
    beta 2 n 1 = 2 * n * ((n : ℝ) - 1) / ((n : ℝ) + 1)^2 := by
  unfold beta
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
  · simp only [Nat.zero_add]
    rw [coeff_one, coeff_two_param_two hn]
    have h : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [show (2 : ℝ) + n - 1 = n + 1 by ring]
    field_simp [h]
  · intro j _ hj
    rw [coeff_param_two_eq_zero (show 2 < j + 1 + 1 by omega), mul_zero]

/-- At parameter two the sign polynomial is constant for every degree at least two. -/
theorem Q_param_two {n : ℕ} (hn : 2 ≤ n) :
    Q 2 n = C (2 * n * ((n : ℝ) - 1) / ((n : ℝ) + 1)^2) := by
  unfold Q
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
  · simp [Polynomial.Chebyshev.U_zero, beta_one_param_two hn]
  · intro k _ hk
    simp [beta_param_two_eq_zero (show 2 ≤ k + 1 by omega)]

/-- The parameter-two boundary gives equality at every evaluation point. -/
theorem param_two_endpoint_minimum {n : ℕ} (hn : 2 ≤ n) (x : ℝ) :
    (Q 2 n).eval (-1) = (Q 2 n).eval x := by
  simp [Q_param_two hn]

end

end D5.S3.Analytic.Polynomial.DencilEndpointMinimum
