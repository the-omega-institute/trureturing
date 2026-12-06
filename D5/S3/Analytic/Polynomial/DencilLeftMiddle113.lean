/- GID: D5/S3/Analytic/Polynomial/DencilLeftMiddle113
   generality: G
   mirror-B: D5/B/S3/Analytic/Polynomial/DencilLeftMiddle113
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Dencil's quantitative comparison through three quarters from odd degree 113. -/

module

public import D5.S3.Analytic.Polynomial.DencilNormalizedCorrelation
import all D5.S3.Analytic.Polynomial.DencilSmoothCorrelation
import all D5.S3.Analytic.Polynomial.DencilSmoothEndpoint
import all D5.S3.Analytic.Polynomial.DencilOscillatoryCoefficients
import all D5.S3.Analytic.Polynomial.DencilOscillatoryComparison
import all D5.S3.Analytic.Polynomial.DencilLimitingSecant
import all D5.S3.Analytic.Polynomial.DencilLeftMiddleComparison
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dencil's left and middle interval comparison from degree 113

The comparison through `x = 3/4` retains the quadratic term of the limiting secant
on the interval where the smooth error is largest relative to the secant.
-/

open Set Filter MeasureTheory intervalIntegral Complex Polynomial
open scoped ComplexConjugate Topology

namespace D5.S3.Analytic.Polynomial.DencilEndpointMinimum

noncomputable section

private theorem abs_smooth_error_le_of_nonneg_x_at_113 {t u : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 111 ≤ k) (hu : 0 < u) (huπ : u < Real.pi)
    (hc : |Real.cos u| ≤ 3 / 4) :
    |normalizedBetaSmoothCorrelation t k u -
      betaD t k * limitingCorrelationIntegral t (-Real.cos u)| ≤ (53 / 10) * ((1 - t) / k) := by
  exact abs_smooth_error_le_on_middle_arc ht ht₁ hk hu huπ hc

private theorem normalizedBetaOscillatoryAtZero_lt_of_cos_ge_at_113 {t u : ℝ}
    (ht : 0 < t) (ht₁ : t < 1) {k : ℕ} (hk : 111 ≤ k)
    (hu : 0 < u) (huπ : u < Real.pi) (hc : -(3 / 4) ≤ Real.cos u) :
    normalizedBetaOscillatoryAtZero t k < normalizedBetaOscillatory t k u := by
  exact normalizedBetaOscillatoryAtZero_lt_of_cos_ge_of_short_arc ht ht₁ hk
    hu huπ hc (angle_le_short_arc_of_cos_ge huπ.le)

private theorem smooth_gain_of_error_bound_at_113 {t x b c D : ℝ} {k : ℕ}
    (ht : 0 < t) (ht₁ : t < 1) (hk : 111 ≤ k) (hx : -1 < x)
    (hb : 0 ≤ b) (hbudget : c ≤ 111 * ((112 / 113) * b - 1222 / 1567875))
    (hcoef : 0 ≤ (112 / 113) * b - 1222 / 1567875)
    (hsec : b * (1 - t) ≤
      (limitingCorrelationIntegral t x - limitingCorrelationIntegral t (-1)) / (x + 1))
    (hD : |D| ≤ c * ((1 - t) / (k : ℝ)) * (x + 1)) :
    (1222 / 1567875) * (1 - t) * (x + 1) ≤
      betaD t k * (limitingCorrelationIntegral t x - limitingCorrelationIntegral t (-1)) + D := by
  exact smooth_gain_from_secant ht ht₁ hk (by norm_num) hx (by norm_num)
    hb hbudget hcoef hsec hD

private theorem smooth_gain_at_113 {t u : ℝ} (ht : 0 < t)
    (ht₁ : t < 1) {k : ℕ} (hk : 111 ≤ k) (hu : 0 < u) (huπ : u < Real.pi)
    (hcos : -(3 / 4) ≤ Real.cos u) :
    (1222 / 1567875) * (1 - t) * (1 - Real.cos u) ≤
      normalizedBetaSmoothCorrelation t k u -
        (betaD t k * limitingCorrelationIntegral t (-1) + normalizedBetaSmoothErrorAtZero t k) := by
  refine smooth_gain_on_left_middle ht ht₁ hk hu huπ hcos
    (smooth_error_endpoint_bound_refined ht ht₁ hk).le ?_
    (abs_smooth_error_le_of_nonneg_x_at_113 ht ht₁ hk hu huπ)
    (fun hx hb hbudget hcoef hsec hD =>
      smooth_gain_of_error_bound_at_113 ht ht₁ hk hx hb hbudget hcoef hsec hD)
    (middleSecant := 171 / 2000) (by norm_num)
    (by constructor <;> norm_num) (by constructor <;> norm_num) (by norm_num) (by norm_num)
  intro x hx hx' hξ₀
  have hsec := limiting_secant_reflection_with_quadratic ht ht₁ hx hx'
    (q₂ := 1) (by norm_num) (by norm_num)
  have hξ₂ : (1 / 4 : ℝ) ^ 2 ≤ (x + 1) ^ 2 := by gcongr
  have hb : (171 / 2000 : ℝ) ≤ 19 / 240 + (3 * (x + 1) / 4) *
      (118129 / 2025000 - 8761331 / 318937500) +
        (1 / 2) * (x + 1) ^ 2 * (16420123591 / 861131250000) := by
    linarith only [hξ₀, hξ₂]
  exact (mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr ht₁.le)).trans hsec

private theorem Q_div_at_endpoint_eq_of_degree_ge_113 {t : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 111 ≤ k) (hkOdd : Odd k) :
    (Q (1 + t) (k + 2)).eval (-1) / (normalizer (1 + t) (k + 2) ^ 2 * t * betaRho t k) =
      (betaD t k * limitingCorrelationIntegral t (-1) + normalizedBetaSmoothErrorAtZero t k) /
        betaRho t k + normalizedBetaOscillatoryAtZero t k := by
  exact Q_div_at_endpoint_eq_of_oscillatory_limit ht ht₁ (by omega) hkOdd
    (oscillatory_endpoint_limit_ge_113 ht ht₁ hk)

/-- The quantitative endpoint gap on `[-1, 3/4]` for odd degrees at least 113. -/
public theorem endpoint_minimum_left_middle_of_odd_degree_ge_113
    {t x : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 111 ≤ k) (hkOdd : Odd k) (hx : -1 ≤ x) (hx' : x ≤ 3 / 4) :
    (Q (1 + t) (k + 2)).eval (-1) ≤ (Q (1 + t) (k + 2)).eval x ∧
      (-1 < x → (Q (1 + t) (k + 2)).eval (-1) < (Q (1 + t) (k + 2)).eval x) ∧
      normalizer (1 + t) (k + 2) ^ 2 * t * (1 - t) * (x + 1) * (1222 / 1567875) ≤
        (Q (1 + t) (k + 2)).eval x - (Q (1 + t) (k + 2)).eval (-1) := by
  exact endpoint_minimum_left_middle_of_normalized_gain ht ht₁ hx hx' (by norm_num)
    (Q_div_eq_smooth_add_oscillatory_on_arc ht ht₁ hkOdd)
    (Q_div_at_endpoint_eq_of_degree_ge_113 ht ht₁ hk hkOdd)
    (smooth_gain_at_113 ht ht₁ hk)
    (fun hu huπ hc => (normalizedBetaOscillatoryAtZero_lt_of_cos_ge_at_113 ht ht₁ hk hu huπ hc).le)

end

end D5.S3.Analytic.Polynomial.DencilEndpointMinimum
