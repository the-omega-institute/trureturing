/- GID: D5/S3/Analytic/ChammamHermiteIndex
   generality: I
   mirror-B: D5/B/S3/Analytic/ChammamHermiteIndex
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.RingTheory.Polynomial.Hermite.Basic, mathlib/module/Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral]
   utility: none
   digest: Chammam's exact Hermite positivity index and strict positivity set. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Analytic.ChammamCauchyPositivity
import D5.S3.Analytic.ChammamHermiteIndex.MomentOperators
import D5.S3.Analytic.ChammamHermiteIndex.MixturePositivity
import D5.S3.Analytic.ChammamHermiteIndex.PolynomialCertificate
import D5.S3.Analytic.KummerRatio.BetaIntegral
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.RingTheory.Polynomial.Hermite.Basic
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial

/-!
# Chammam's Hermite Cauchy positivity index

The Hermite functional has the normalized Gaussian moments of variance 1/2.
For the ordinary Cauchy powers its positivity set is `[0, 2]`, and its
strict positivity set among positive exponents is `(0, 2]`.
-/

namespace D5.S3.Analytic.ChammamHermiteIndex

open private Hermite.H Hermite.H_one from
  D5.S3.Analytic.ChammamHermiteIndex.MomentOperators

/-- The normalized Hermite moment functional for the formal Cauchy power. -/
noncomputable def hermiteFunctional : D5.S3.Analytic.ChammamCauchyPositivity.Functional :=
  ⟨Hermite.H, Hermite.H_one⟩

/-! ## Positivity for exponents in the closed interval -/

namespace Positivity

noncomputable section

open Set MeasureTheory Filter
open scoped BigOperators Topology Real
open Polynomial (X)
open D5.S3.Analytic.ChammamCauchyPositivity
open private Hermite.Poly from
  D5.S3.Analytic.ChammamHermiteIndex.MomentOperators
open private series_cauchyPower_two cauchyPower_zero_eq_dirac cauchyPower_strictly_positive_of_beta
  CauchySquare.square CauchySquare.squareMoment CauchySquare.square_X_pow
  CauchySquare.square_strictly_positive from
  D5.S3.Analytic.ChammamHermiteIndex.MixturePositivity

/-- The ordinary Hermite convolution is the formal Cauchy power at two. -/
private theorem square_eq_cauchyPower_two :
    CauchySquare.square = (cauchyPower hermiteFunctional 2).val := by
  apply (Polynomial.basisMonomials ℝ).ext
  intro n
  simp only [Polynomial.coe_basisMonomials, Polynomial.monomial_one_right_eq_X_pow,
    CauchySquare.square_X_pow]
  have h := congrArg (PowerSeries.coeff n) (series_cauchyPower_two hermiteFunctional)
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simpa [series, moment, hermiteFunctional, CauchySquare.squareMoment]
    using h.symm

private theorem cauchyPower_two_strictly_positive (p : Hermite.Poly) (hp : p ≠ 0) :
    0 < (cauchyPower hermiteFunctional 2).val (p ^ 2) := by
  rw [← square_eq_cauchyPower_two]
  exact CauchySquare.square_strictly_positive p hp

/-- Every nonzero polynomial square has positive expectation for `0 < s < 2`. -/
private theorem cauchyPower_strictly_positive_of_lt_two {s : ℝ} (hs : 0 < s) (hs₂ : s < 2)
    (p : Hermite.Poly) (hp : p ≠ 0) : 0 < (cauchyPower hermiteFunctional s).val (p ^ 2) := by
  have h := cauchyPower_strictly_positive_of_beta (cauchyPower hermiteFunctional 2)
    cauchyPower_two_strictly_positive (r := s / 2) (by linarith) (by linarith) p hp
  rwa [cauchyPower_mul, show 2 * (s / 2) = s by ring] at h

private theorem cauchyPower_zero_apply (p : Hermite.Poly) :
    (cauchyPower hermiteFunctional 0).val p = p.eval 0 := by
  rw [cauchyPower_zero_eq_dirac]
  rfl

/-- The Hermite positivity set contains the entire closed interval [0, 2]. -/
private theorem Icc_subset_Ip : Icc 0 2 ⊆ Ip hermiteFunctional := by
  intro s hs
  refine ⟨hs.1, fun p => ?_⟩
  rcases eq_or_lt_of_le hs.1 with hs₀ | hs₀
  · subst s
    rw [cauchyPower_zero_apply, Polynomial.eval_pow]
    exact sq_nonneg _
  by_cases hp : p = 0
  · simp [hp]
  rcases eq_or_lt_of_le hs.2 with hs₂ | hs₂
  · subst s
    exact (cauchyPower_two_strictly_positive p hp).le
  · exact (cauchyPower_strictly_positive_of_lt_two hs₀ hs₂ p hp).le

end

end Positivity

/-! ## Exclusion of exponents greater than two -/

namespace Exclusion

noncomputable section

open MeasureTheory Polynomial Set
open private dad operatorFunctional dad_polynomial_square_nonneg RankOne.Positive from
  D5.S3.Analytic.ChammamHermiteIndex.MomentOperators
open private BetaMixture.betaAverage_operatorFunctional_eq_cauchyPower
  Positivity.continuousOn_operatorFunctional from
  D5.S3.Analytic.ChammamHermiteIndex.MixturePositivity
open D5.S3.Analytic.ChammamCauchyPositivity
open private H Hermite.Poly gaussianExpectation H_eq_gaussianExpectation
  integrable_eval_mul_gaussian gaussianExpectation_rational_le from
  D5.S3.Analytic.ChammamHermiteIndex.MomentOperators
open private Q Q_half q upper_certificate BetaRate.normalizedBetaIntegral
  BetaRate.normalized_beta_scaled_rate_contradiction from
  D5.S3.Analytic.ChammamHermiteIndex.PolynomialCertificate

/-- At each positive scale `y` there is a certificate whose Hermite expectation is at most
`5 * y`. -/
private theorem exists_H_Q_le {y : ℝ} (hy : 0 < y) : ∃ k : Hermite.Poly, H (Q y k) ≤ 5 * y := by
  obtain ⟨m, hm⟩ := exists_nat_ge (max 1 (y ^ (-5 : ℤ)))
  obtain ⟨k, _, hQ, hsmall⟩ := upper_certificate m hy hm
  let R : ℝ → ℝ := fun x => y ^ 2 / (x ^ 2 + y ^ 2)
  let weight : ℝ → ℝ := fun x => Real.exp (-(x ^ 2))
  have hden (x : ℝ) : 0 < x ^ 2 + y ^ 2 := by positivity
  have hR_nonneg (x : ℝ) : 0 ≤ R x := div_nonneg (sq_nonneg y) (hden x).le
  have hR_le_one (x : ℝ) : R x ≤ 1 :=
    (div_le_one (hden x)).mpr (le_add_of_nonneg_left (sq_nonneg x))
  have hweight : Integrable weight := by
    simpa only [weight, eval_one, one_mul] using integrable_eval_mul_gaussian (1 : Hermite.Poly)
  have hR_cont : Continuous R :=
    continuous_const.div (by fun_prop) (fun x => (hden x).ne')
  have hR_integrable : Integrable (fun x => R x * weight x) := by
    apply hweight.mono' ((hR_cont.mul (by dsimp [weight]; fun_prop)).aestronglyMeasurable)
    exact ae_of_all _ fun x => by
      have hw : 0 ≤ weight x := (Real.exp_pos _).le
      change ‖R x * weight x‖ ≤ weight x
      rw [Real.norm_of_nonneg (mul_nonneg (hR_nonneg x) hw)]
      exact mul_le_of_le_one_left hw (hR_le_one x)
  have hq_integrable : Integrable (fun x => ((q m y ^ 2).eval x) * weight x) :=
    integrable_eval_mul_gaussian _
  have hcompare :
      (∫ x, (Q y k).eval x * weight x) ≤
        (∫ x, R x * weight x) + (∫ x, (q m y ^ 2).eval x * weight x) := by
    rw [← integral_add hR_integrable hq_integrable]
    apply integral_mono (integrable_eval_mul_gaussian _) (hR_integrable.add hq_integrable)
    intro x
    simp only [Pi.add_apply, ← add_mul]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    rw [hQ x, eval_pow]
    have hfrac : x ^ 2 / (x ^ 2 + y ^ 2) ≤ 1 :=
      (div_le_one (hden x)).mpr (le_add_of_nonneg_right (sq_nonneg y))
    exact add_le_add_right (mul_le_of_le_one_left (sq_nonneg _) hfrac) (R x)
  refine ⟨k, ?_⟩
  calc
    H (Q y k) ≤ gaussianExpectation R + H (q m y ^ 2) := by
      rw [H_eq_gaussianExpectation (Q y k), H_eq_gaussianExpectation (q m y ^ 2)]
      unfold gaussianExpectation
      rw [← add_div]
      exact div_le_div_of_nonneg_right hcompare (Real.sqrt_nonneg _)
    _ ≤ 5 * y := by
      have hR := gaussianExpectation_rational_le y hy
      change gaussianExpectation R ≤ 4 * y at hR
      linarith only [hR, hsmall]

private theorem cauchyPower_one (w : Functional) : cauchyPower w 1 = w := by
  have hc : (series w).constantCoeff = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, series, PowerSeries.coeff_mk]
    simp [moment]
  have hz : (series w - 1).constantCoeff = 0 := by simp [hc]
  have hsubst := PowerSeries.HasSubst.of_constantCoeff_zero' hz
  have hSeries : series (cauchyPower w 1) = series w := by
    rw [series_cauchyPower, one_smul, PowerSeries.logOf_eq,
      ← PowerSeries.subst_comp_subst_apply PowerSeries.HasSubst.log hsubst,
      PowerSeries.subst_exp_log, PowerSeries.subst_add hsubst, PowerSeries.subst_X hsubst,
      ← PowerSeries.coe_substAlgHom hsubst (R := ℝ), map_one, add_sub_cancel]
  apply Subtype.ext
  apply (Polynomial.basisMonomials ℝ).ext
  intro n
  simpa [series, Polynomial.coe_basisMonomials, Polynomial.monomial_one_right_eq_X_pow, moment]
    using congrArg (PowerSeries.coeff n) hSeries

/-- Every real Cauchy power of the Hermite functional with exponent greater than two
fails positivity on polynomial squares. -/
private theorem not_positive_cauchyPower {s : ℝ} (hs : 2 < s) :
    ¬ Positive (cauchyPower hermiteFunctional s) := by
  intro hpositive
  let w := cauchyPower hermiteFunctional s
  let r : ℝ := s⁻¹
  have hs_pos : 0 < s := by linarith
  have hr : 0 < r := inv_pos.mpr hs_pos
  have hr_half : r < 1 / 2 := by
    simpa only [r, one_div] using (inv_lt_inv₀ hs_pos (by norm_num : (0 : ℝ) < 2)).2 hs
  have hr_one : r < 1 := by linarith
  have hrecompose : cauchyPower w r = hermiteFunctional := by
    rw [show w = cauchyPower hermiteFunctional s from rfl, cauchyPower_mul,
      show s * r = 1 from mul_inv_cancel₀ hs_pos.ne', cauchyPower_one]
  have hw : RankOne.Positive w := hpositive
  let C : ℝ := 1 + w.val (X ^ 2)
  have hC_one : 1 ≤ C := le_add_of_nonneg_right (hw X)
  have hC : 0 < C := zero_lt_one.trans_le hC_one
  let k (y : ℝ) : Hermite.Poly := if hy : 0 < y then Classical.choose (exists_H_Q_le hy) else 0
  have hk {y : ℝ} (hy : 0 < y) : H (Q y (k y)) ≤ 5 * y := by
    rw [show k y = Classical.choose (exists_H_Q_le hy) from dite_eq_left hy]
    exact Classical.choose_spec (exists_H_Q_le hy)
  let f (y t : ℝ) : ℝ := (operatorFunctional w (dad w t)).val (Q y (k y))
  refine BetaRate.normalized_beta_scaled_rate_contradiction hr hr_half hC zero_lt_one
    (f := f) (fun y _ => Positivity.continuousOn_operatorFunctional w (Q y (k y))) ?_ ?_ ?_
  · intro y _ t _
    have hpos := dad_polynomial_square_nonneg hw t
    simpa only [f, Q, map_add] using
      add_nonneg (hpos (1 + X ^ 2 * k y)) (hpos (X * Polynomial.C y * k y))
  · intro y hy t ht
    have ht_one : t ≤ 1 := ht.2.trans ((div_le_one hC).mpr
      ((pow_le_one₀ hy.1.le hy.2.le).trans hC_one))
    exact Q_half w hw ht.1.le y (k y) ht.2 (Or.inr ht_one)
  · intro y hy
    have hmixture := BetaMixture.betaAverage_operatorFunctional_eq_cauchyPower
      w hr hr_one (Q y (k y))
    change BetaRate.normalizedBetaIntegral r (f y) =
      (cauchyPower w r).val (Q y (k y)) at hmixture
    rw [hmixture, hrecompose]
    exact hk hy.1

end

end Exclusion

/-! ## Exact positivity index and raw moments -/

section Results

open Set
open Polynomial (X)
open scoped Nat
open D5.S3.Analytic.ChammamCauchyPositivity
open private H Hermite.Poly Hermite.H_X_pow Hermite.moment Hermite.moment_even
  Hermite.moment_odd from
  D5.S3.Analytic.ChammamHermiteIndex.MomentOperators

/-- The nonnegative exponents with positive Hermite Cauchy powers form `[0, 2]`. -/
private theorem Ip_eq_Icc : Ip hermiteFunctional = Icc 0 2 := by
  apply Subset.antisymm _ Positivity.Icc_subset_Ip
  intro s hs
  have hs₀ : 0 ≤ s := hs.1
  have hs₂ : s ≤ 2 := le_of_not_gt fun h =>
    Exclusion.not_positive_cauchyPower h hs.2
  exact ⟨hs₀, hs₂⟩

/-- The Hermite Cauchy positivity index is attained at two. -/
private theorem J_eq_two : J hermiteFunctional = (2 : EReal) := by
  change sSup ((fun s : ℝ => (s : EReal)) '' Ip hermiteFunctional) = ((2 : ℝ) : EReal)
  apply le_antisymm
  · apply sSup_le
    rintro _ ⟨s, hs, rfl⟩
    rw [Ip_eq_Icc] at hs
    exact EReal.coe_le_coe_iff.mpr hs.2
  · apply le_sSup
    exact ⟨2, Positivity.Icc_subset_Ip ⟨by norm_num, le_rfl⟩, rfl⟩

/-- For a positive exponent, strict positivity on nonzero squares holds exactly up to two. -/
private theorem cauchyPower_strictly_positive_iff {s : ℝ} (hs : 0 < s) :
    (∀ p : Hermite.Poly, p ≠ 0 → 0 < cauchyPower hermiteFunctional s (p ^ 2)) ↔ s ≤ 2 := by
  constructor
  · intro h
    have hmem : s ∈ Ip hermiteFunctional := by
      refine ⟨hs.le, fun p => ?_⟩
      by_cases hp : p = 0
      · simp [hp]
      · exact (h p hp).le
    rw [Ip_eq_Icc] at hmem
    exact hmem.2
  · intro hs₂ p hp
    rcases lt_or_eq_of_le hs₂ with hs₂ | rfl
    · exact Positivity.cauchyPower_strictly_positive_of_lt_two hs hs₂ p hp
    · exact Positivity.cauchyPower_two_strictly_positive p hp

private theorem strict_positive_exponents_eq_Ioc :
    {s : ℝ | 0 < s ∧ ∀ p : Hermite.Poly, p ≠ 0 → 0 < cauchyPower hermiteFunctional s (p ^ 2)} =
      Ioc 0 2 := by
  ext s
  simp only [mem_ofPred_eq, mem_Ioc]
  exact and_congr_right fun hs => cauchyPower_strictly_positive_iff hs

/-- The even raw moments of the Hermite functional in factorial form. -/
private theorem H_X_pow_even (k : ℕ) : H (X ^ (2 * k)) = ((2 * k)! : ℝ) / (4 ^ k * (k ! : ℝ)) := by
  rw [Hermite.H_X_pow]
  cases k with
  | zero => norm_num [Hermite.moment]
  | succ k =>
      have hindex : 2 * (k + 1) - 1 + 1 = 2 * (k + 1) := by omega
      have hfactorial :
          ((2 * (k + 1))! : ℝ) =
            2 ^ (k + 1) * ((k + 1)! : ℝ) * ((2 * (k + 1) - 1)‼ : ℝ) := by
        have h := Nat.factorial_eq_mul_doubleFactorial (2 * (k + 1) - 1)
        rw [hindex, Nat.doubleFactorial_two_mul] at h
        exact_mod_cast h
      have hfactorial_pos : (0 : ℝ) < ((k + 1)! : ℝ) := by
        exact_mod_cast Nat.factorial_pos (k + 1)
      rw [Hermite.moment_even, hfactorial, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
      field_simp [hfactorial_pos.ne']

/-- The odd raw moments of the Hermite functional vanish. -/
private theorem H_X_pow_odd (k : ℕ) : H (X ^ (2 * k + 1)) = 0 := by
  rw [Hermite.H_X_pow, Hermite.moment_odd]

/-- Chammam Q7.2 for the normalized Hermite moments and ordinary Cauchy powers. -/
theorem chammam_q7_2 :
    (∀ k : ℕ, hermiteFunctional (X ^ (2 * k)) = ((2 * k)! : ℝ) / (4 ^ k * (k ! : ℝ))) ∧
    (∀ k : ℕ, hermiteFunctional (X ^ (2 * k + 1)) = 0) ∧
    Ip hermiteFunctional = Icc 0 2 ∧
    J hermiteFunctional = (2 : EReal) ∧
    {s : ℝ | 0 < s ∧ ∀ p : Polynomial ℝ, p ≠ 0 →
      0 < cauchyPower hermiteFunctional s (p ^ 2)} = Ioc 0 2 :=
  ⟨H_X_pow_even, H_X_pow_odd, Ip_eq_Icc, J_eq_two, strict_positive_exponents_eq_Ioc⟩

end Results

end D5.S3.Analytic.ChammamHermiteIndex
