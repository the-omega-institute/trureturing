/- GID: D5/S3/Analytic/Polynomial/DencilBetaIntegral
   generality: P
   mirror-B: D5/B/S3/Analytic/Polynomial/DencilBetaIntegral
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Euler beta integration of the second derivative of Dencil's terminating polynomial. -/

module

public import D5.S3.Analytic.Polynomial.DencilLagAbel
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The real beta integral for Dencil's terminating polynomial

Section 19 of Dencil, [arXiv:2612.04540v1](https://arxiv.org/html/2612.04540v1#S19),
defines the finite hypergeometric polynomial and the sign polynomial using the negative
lag correlation and the second-kind Chebyshev polynomials. Here `t = α - 1` and the degree
is `m + 2`, so the source's `N = n - 1` is `m + 1`.

The coefficient recurrence gives the Euler integral used in Section 20.1 for all real
`R` and `0 < t < 1`. For odd degree and `R > 0`, splitting at `v = 1 / (1 + R)`
gives the two beta-weighted integrals, with the sign determined by the odd power
`N - 1`. The theorem uses the unnormalized integrals. Dividing them by the masses
`B(N + t, 1 - t)` and `B(N, 1 + t)` gives the two expectations in equation (20.2).

[Section 20.1](https://arxiv.org/html/2612.04540v1#S20.SS1).
-/

open Finset Polynomial MeasureTheory intervalIntegral
open scoped BigOperators

namespace D5.S3.Analytic.Polynomial.DencilEndpointMinimum

@[expose] public noncomputable section

/-- The terminating polynomial of Section 19, in the Pochhammer coefficients of the source. -/
def terminatingPolynomial (α : ℝ) (n : ℕ) : ℝ[X] :=
  ∑ j ∈ range (n + 1), monomial j (coeff α n j)

/-- The real Euler beta integral, used at positive parameters. -/
def realBetaIntegral (a b : ℝ) : ℝ :=
  ∫ v : ℝ in 0..1, v ^ (a - 1) * (1 - v) ^ (b - 1)

private theorem ofReal_realBetaIntegral (a b : ℝ) :
    (realBetaIntegral a b : ℂ) = Complex.betaIntegral a b := by
  rw [realBetaIntegral, ← intervalIntegral.integral_ofReal, Complex.betaIntegral]
  apply integral_congr_uIoo
  rw [Set.uIoo_of_le zero_le_one]
  intro v hv
  simp only [Complex.ofReal_mul, Complex.ofReal_cpow hv.1.le,
    Complex.ofReal_cpow (sub_nonneg.mpr hv.2.le), Complex.ofReal_sub, Complex.ofReal_one]

private theorem realBetaIntegral_shift {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    realBetaIntegral (a + 1) b = a / b * realBetaIntegral a (b + 1) := by
  have h := Complex.betaIntegral_recurrence
    (u := (a : ℂ)) (v := (b : ℂ)) ha hb
  simp only [← Complex.ofReal_one, ← Complex.ofReal_add, ← ofReal_realBetaIntegral,
    ← Complex.ofReal_mul, Complex.ofReal_inj] at h
  rw [div_mul_eq_mul_div, eq_div_iff (ne_of_gt hb), mul_comm _ b]
  exact h.symm

private theorem realBetaIntegral_ne_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    realBetaIntegral a b ≠ 0 := by
  intro h
  have hB := ofReal_realBetaIntegral a b
  rw [h, Complex.ofReal_zero] at hB
  have hΓ := Complex.Gamma_mul_Gamma_eq_betaIntegral
    (s := (a : ℂ)) (t := (b : ℂ)) ha hb
  rw [← hB, mul_zero] at hΓ
  exact (mul_ne_zero (Complex.Gamma_ne_zero_of_re_pos ha)
    (Complex.Gamma_ne_zero_of_re_pos hb)) hΓ

private theorem secondCoeff_zero (t : ℝ) (ht : 0 < t) (m : ℕ) :
    2 * coeff (1 + t) (m + 2) 2 =
      normalizer (1 + t) (m + 2) * t * ((m : ℝ) + 1) / ((m : ℝ) + 1 + t) := by
  rw [show (2 : ℕ) = 1 + 1 by rfl,
    coeff_succ_terminating (by linarith : 1 < 1 + t) (by omega), coeff_one, normalizer]
  push_cast
  have h₁ : (m : ℝ) + 1 + t ≠ 0 := by positivity
  have h₂ : (m : ℝ) + 2 + t ≠ 0 := by positivity
  rw [show (m : ℝ) + 2 - 1 + (1 + t) - 1 = (m : ℝ) + 1 + t by ring,
    show 1 + t + ((m : ℝ) + 2) - 1 = (m : ℝ) + 2 + t by ring]
  field_simp
  ring

private theorem secondCoeff_succ (t : ℝ) (ht : 0 < t) {m j : ℕ} (hj : j < m) :
    ((j : ℝ) + 1 + 2) * (j + 1 + 1) * coeff (1 + t) (m + 2) (j + 1 + 2) =
      (((j : ℝ) + 2) * (j + 1) * coeff (1 + t) (m + 2) (j + 2)) *
        (((m : ℝ) - j) / (j + 1) * ((1 - t + j) / ((m : ℝ) + t - j))) := by
  rw [show j + 1 + 2 = (j + 2) + 1 by omega,
    coeff_succ_terminating (by linarith : 1 < 1 + t) (by omega)]
  push_cast
  have hjm : (j : ℝ) < m := by exact_mod_cast hj
  have h₁ : (j : ℝ) + 1 ≠ 0 := by positivity
  have h₂ : (j : ℝ) + 2 + 1 ≠ 0 := by positivity
  have h₃ : (m : ℝ) + t - j ≠ 0 := by linarith
  rw [show (m : ℝ) + 2 - ((j : ℝ) + 2) + (1 + t) - 1 = (m : ℝ) + t - j by ring]
  field_simp
  ring

private theorem choose_succ_real {m j : ℕ} (hj : j ≤ m) :
    (m.choose (j + 1) : ℝ) = (m.choose j : ℝ) * (((m : ℝ) - j) / (j + 1)) := by
  have h : (m.choose (j + 1) : ℝ) * ((j : ℝ) + 1) =
      (m.choose j : ℝ) * ((m : ℝ) - j) := by
    exact_mod_cast Nat.choose_succ_right_eq m j
  rw [← mul_div_assoc, eq_div_iff (by positivity)]
  exact h

private theorem secondCoeff_eq_beta (t : ℝ) (ht : 0 < t) (ht₁ : t < 1)
    (m : ℕ) {j : ℕ} (hj : j ≤ m) :
    ((j : ℝ) + 2) * (j + 1) * coeff (1 + t) (m + 2) (j + 2) =
      (2 * coeff (1 + t) (m + 2) 2 / realBetaIntegral (1 - t) ((m : ℝ) + 1 + t)) *
        ((m.choose j : ℝ) * realBetaIntegral (1 - t + j) ((m : ℝ) + 1 + t - j)) := by
  induction j with
  | zero =>
    simp only [Nat.cast_zero, zero_add, mul_one, Nat.choose_zero_right, Nat.cast_one, one_mul,
      add_zero, sub_zero]
    rw [div_mul_cancel₀ _ (realBetaIntegral_ne_zero (by linarith) (by positivity))]
  | succ j ih =>
    have hjm : j < m := by omega
    have hjm' : (j : ℝ) < m := by exact_mod_cast hjm
    have hs := realBetaIntegral_shift (a := 1 - t + j) (b := (m : ℝ) + t - j)
      (by linarith [Nat.cast_nonneg (α := ℝ) j]) (by linarith)
    rw [show (m : ℝ) + t - j + 1 = (m : ℝ) + 1 + t - j by ring] at hs
    rw [Nat.cast_add, Nat.cast_one, secondCoeff_succ t ht hjm,
      ih (Nat.le_of_lt hjm), choose_succ_real (Nat.le_of_lt hjm),
      show 1 - t + ((j : ℝ) + 1) = 1 - t + j + 1 by ring,
      show (m : ℝ) + 1 + t - ((j : ℝ) + 1) = (m : ℝ) + t - j by ring, hs]
    ring

private theorem betaWeight_integrable {t : ℝ} (ht : 0 < t) (ht₁ : t < 1) :
    IntervalIntegrable (fun v : ℝ => v ^ (-t) * (1 - v) ^ t) volume 0 1 := by
  apply IntervalIntegrable.mul_continuousOn
  · exact intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -t)
  · exact (continuous_const.sub continuous_id).continuousOn.rpow_const fun _ _ => Or.inr ht.le

private theorem integral_eq_betaSum (t : ℝ) (ht : 0 < t) (ht₁ : t < 1) (m : ℕ) (R : ℝ) :
    (∫ v : ℝ in 0..1, v ^ (-t) * (1 - v) ^ t * (1 - (1 + R) * v) ^ m) =
      ∑ j ∈ range (m + 1), (m.choose j : ℝ) * (-R) ^ j *
        realBetaIntegral (1 - t + j) ((m : ℝ) + 1 + t - j) := by
  let term (j : ℕ) (v : ℝ) :=
    v ^ (-t) * (1 - v) ^ t * ((m.choose j : ℝ) * (-R) ^ j * v ^ j * (1 - v) ^ (m - j))
  calc
    _ = ∫ v : ℝ in 0..1, ∑ j ∈ range (m + 1), term j v := by
      congr 1
      funext v
      rw [show 1 - (1 + R) * v = (-R) * v + (1 - v) by ring, add_pow, mul_sum]
      apply sum_congr rfl
      intro j _
      rw [mul_pow]
      dsimp [term]
      ring
    _ = ∑ j ∈ range (m + 1), ∫ v : ℝ in 0..1, term j v := by
      apply intervalIntegral.integral_finsetSum
      intro j _
      apply (betaWeight_integrable ht ht₁).mul_continuousOn
      fun_prop
    _ = _ := by
      apply sum_congr rfl
      intro j hj
      unfold realBetaIntegral
      rw [← intervalIntegral.integral_const_mul]
      apply integral_congr_uIoo
      rw [Set.uIoo_of_le zero_le_one]
      intro v hv
      have hjm : j ≤ m := by simpa using hj
      have hv' : 0 < 1 - v := sub_pos.mpr hv.2
      dsimp [term]
      rw [show 1 - t + (j : ℝ) - 1 = -t + j by ring,
        show (m : ℝ) + 1 + t - j - 1 = t + ((m - j : ℕ) : ℝ) by
          rw [Nat.cast_sub hjm]; ring,
        Real.rpow_add hv.1, Real.rpow_add hv', Real.rpow_natCast, Real.rpow_natCast]
      ring

private theorem eval_secondDerivative (α : ℝ) (m : ℕ) (x : ℝ) :
    (derivative (derivative (terminatingPolynomial α (m + 2)))).eval x =
      ∑ j ∈ range (m + 1), ((j : ℝ) + 2) * (j + 1) *
        coeff α (m + 2) (j + 2) * x ^ j := by
  unfold terminatingPolynomial
  rw [show m + 2 + 1 = 2 + (m + 1) by omega, sum_range_add]
  simp only [sum_range_succ _ 1, sum_range_one, derivative_add, derivative_monomial_succ,
    monomial_zero_left, derivative_C, zero_add, derivative_sum, eval_finsetSum]
  apply sum_congr rfl
  intro j _
  rw [show 2 + j = (j + 1) + 1 by omega, derivative_monomial_succ,
    derivative_monomial_succ, eval_monomial, show j + 1 + 1 = j + 2 by omega]
  push_cast
  ring

/-- The real Euler integral for `P''(-R)`. No parity or size condition on the
degree `m + 2` is needed. -/
theorem eval_secondDerivative_neg_eq_betaIntegral
    (t : ℝ) (ht : 0 < t) (ht₁ : t < 1) (m : ℕ) (R : ℝ) :
    (derivative (derivative (terminatingPolynomial (1 + t) (m + 2)))).eval (-R) =
      (normalizer (1 + t) (m + 2) * t * ((m : ℝ) + 1) / ((m : ℝ) + 1 + t) /
        realBetaIntegral (1 - t) ((m : ℝ) + 1 + t)) *
        (∫ v : ℝ in 0..1, v ^ (-t) * (1 - v) ^ t * (1 - (1 + R) * v) ^ m) := by
  rw [eval_secondDerivative, integral_eq_betaSum t ht ht₁, mul_sum, ← secondCoeff_zero t ht m]
  apply sum_congr rfl
  intro j hj
  rw [secondCoeff_eq_beta t ht ht₁ m (show j ≤ m by simpa using hj)]
  ring

private theorem integral_beta_split (t : ℝ) (ht : 0 < t) (ht₁ : t < 1)
    (m : ℕ) (hm : Odd m) {R : ℝ} (hR : 0 < R) :
    (∫ v : ℝ in 0..1, v ^ (-t) * (1 - v) ^ t * (1 - (1 + R) * v) ^ m) =
      (1 + R)⁻¹ *
        ((∫ y : ℝ in 0..1, y ^ ((m : ℝ) + t) * (1 - y) ^ (-t) * (1 + R / y) ^ t) -
          R ^ ((m : ℝ) + 1 + t) *
            ∫ z : ℝ in 0..1, z ^ m * (1 - z) ^ t * (1 + R * z) ^ (-t)) := by
  let q : ℝ := (1 + R)⁻¹
  let f (v : ℝ) : ℝ := v ^ (-t) * (1 - v) ^ t * (1 - (1 + R) * v) ^ m
  have hden : 0 < 1 + R := by positivity
  have hq : 0 < q := inv_pos.mpr hden
  have hq₁ : q < 1 := by
    dsimp [q]
    exact inv_lt_one_iff₀.mpr (Or.inr (by linarith))
  have hqmul : (1 + R) * q = 1 := mul_inv_cancel₀ hden.ne'
  have hqend : q + q * R = 1 := by linear_combination hqmul
  have hf : IntervalIntegrable f volume 0 1 := by
    apply (betaWeight_integrable ht ht₁).mul_continuousOn
    fun_prop
  have hleft : IntervalIntegrable f volume 0 q := hf.mono_set (by
    simp only [Set.uIcc_of_le hq.le, Set.uIcc_of_le zero_le_one]
    exact Set.Icc_subset_Icc_right hq₁.le)
  have hright : IntervalIntegrable f volume q 1 := hf.mono_set (by
    simp only [Set.uIcc_of_le hq₁.le, Set.uIcc_of_le zero_le_one]
    exact Set.Icc_subset_Icc_left hq.le)
  have hweight {v : ℝ} (hv : 0 < v) (hv₁ : v ≤ 1) :
      v ^ (-t) * (1 - v) ^ t = ((1 - v) / v) ^ t := by
    rw [Real.rpow_neg hv.le, Real.div_rpow (sub_nonneg.mpr hv₁) hv.le, div_eq_inv_mul]
  have hy :
      (∫ y : ℝ in 0..1, f (q - q * y)) =
        ∫ y : ℝ in 0..1, y ^ ((m : ℝ) + t) * (1 - y) ^ (-t) * (1 + R / y) ^ t := by
    apply integral_congr_Ioo_of_le zero_le_one
    intro y hy
    have hy₀ : 0 < y := hy.1
    have hy₁ : 0 < 1 - y := sub_pos.mpr hy.2
    have hv : 0 < q - q * y := by
      calc
        0 < q * (1 - y) := mul_pos hq hy₁
        _ = q - q * y := by ring
    have hv₁ : q - q * y ≤ 1 := by nlinarith [hy.1, hq]
    have hbase : 1 - (1 + R) * (q - q * y) = y := by
      rw [mul_sub, ← mul_assoc, hqmul]
      ring
    have hratio : (1 - (q - q * y)) / (q - q * y) =
        (y * (1 + R / y)) / (1 - y) := by
      apply (div_eq_div_iff hv.ne' hy₁.ne').mpr
      rw [mul_add, mul_one, mul_div_cancel₀ _ hy.1.ne']
      linear_combination (y - 1) * hqend
    dsimp [f]
    rw [hweight hv hv₁, hbase, hratio,
      Real.div_rpow (by positivity) hy₁.le,
      Real.mul_rpow hy.1.le (by positivity),
      Real.rpow_add hy.1, Real.rpow_natCast, Real.rpow_neg hy₁.le]
    ring
  have hz :
      (∫ z : ℝ in 0..1, f (q + (q * R) * z)) =
        (-R ^ ((m : ℝ) + t)) *
          ∫ z : ℝ in 0..1, z ^ m * (1 - z) ^ t * (1 + R * z) ^ (-t) := by
    rw [← intervalIntegral.integral_const_mul]
    apply integral_congr_Ioo_of_le zero_le_one
    intro z hz
    have hz₀ : 0 < z := hz.1
    have hv : 0 < q + q * R * z := by positivity
    have hv₁ : q + q * R * z ≤ 1 := by
      rw [← hqend]
      exact add_le_add_right (mul_le_of_le_one_right (mul_nonneg hq.le hR.le) hz.2.le) q
    have hbase : 1 - (1 + R) * (q + q * R * z) = -(R * z) := by
      rw [mul_add, ← mul_assoc, ← mul_assoc, hqmul]
      ring
    have hratio : (1 - (q + q * R * z)) / (q + q * R * z) =
        (R * (1 - z)) / (1 + R * z) := by
      apply (div_eq_div_iff hv.ne' (by positivity)).mpr
      linear_combination (1 + R * z) * (-hqend)
    unfold f
    dsimp only
    rw [hweight hv hv₁, hbase, hratio, hm.neg_pow, mul_pow,
      Real.div_rpow (mul_nonneg hR.le (sub_nonneg.mpr hz.2.le)) (by positivity),
      Real.mul_rpow hR.le (sub_nonneg.mpr hz.2.le),
      Real.rpow_add hR, Real.rpow_natCast, Real.rpow_neg (by positivity : 0 ≤ 1 + R * z)]
    ring
  change (∫ v in 0..1, f v) = q * _
  rw [← integral_add_adjacent_intervals hleft hright]
  have hsub := mul_integral_comp_sub_mul (a := 0) (b := 1) (f := f) q q
  have hadd := mul_integral_comp_add_mul (a := 0) (b := 1) (f := f) (q * R) q
  simp only [mul_one, mul_zero, sub_self, sub_zero, hy] at hsub
  simp only [mul_one, mul_zero, add_zero, hqend, hz] at hadd
  rw [← hsub, ← hadd,
    show (m : ℝ) + 1 + t = ((m : ℝ) + t) + 1 by ring, Real.rpow_add_one hR.ne']
  ring

/-- The two beta-weighted integrals on the sides of the zero of
`v ↦ 1 - (1 + R) * v`. In odd degree the negative side is subtracted. -/
theorem eval_secondDerivative_neg_eq_betaSplit
    (t : ℝ) (ht : 0 < t) (ht₁ : t < 1) (m : ℕ) (hm : Odd m) {R : ℝ} (hR : 0 < R) :
    (derivative (derivative (terminatingPolynomial (1 + t) (m + 2)))).eval (-R) =
      (normalizer (1 + t) (m + 2) * t * ((m : ℝ) + 1) / ((m : ℝ) + 1 + t) /
        realBetaIntegral (1 - t) ((m : ℝ) + 1 + t)) * (1 + R)⁻¹ *
        ((∫ y : ℝ in 0..1, y ^ ((m : ℝ) + t) * (1 - y) ^ (-t) * (1 + R / y) ^ t) -
          R ^ ((m : ℝ) + 1 + t) *
            ∫ z : ℝ in 0..1, z ^ m * (1 - z) ^ t * (1 + R * z) ^ (-t)) := by
  rw [eval_secondDerivative_neg_eq_betaIntegral t ht ht₁, integral_beta_split t ht ht₁ m hm hR]
  exact (mul_assoc _ _ _).symm

end

end D5.S3.Analytic.Polynomial.DencilEndpointMinimum
