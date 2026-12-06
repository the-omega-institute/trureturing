/- GID: D5/S3/Analytic/Polynomial/DencilLeftMiddleBound
   generality: G
   mirror-B: D5/B/S3/Analytic/Polynomial/DencilLeftMiddleBound
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Dencil’s strict endpoint comparison through three quarters at large odd degree. -/

module

public import D5.S3.Analytic.Polynomial.DencilNormalizedCorrelation
import all D5.S3.Analytic.Polynomial.DencilSmoothCorrelation
import all D5.S3.Analytic.Polynomial.DencilOscillatoryCoefficients
import all D5.S3.Analytic.Polynomial.DencilOscillatoryComparison
import all D5.S3.Analytic.Polynomial.DencilSmoothEndpoint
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
Combining the smooth and oscillatory estimates gives the strict endpoint comparison on `(-1, 3/4]`.
-/

open Set Filter MeasureTheory intervalIntegral Complex
open scoped ComplexConjugate Topology

namespace D5.S3.Analytic.Polynomial.DencilEndpointMinimum

public noncomputable section

private theorem abs_smooth_error_le_of_nonneg_x {t u : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 115 ≤ k) (hu : 0 < u) (huπ : u < Real.pi)
    (hc : |Real.cos u| ≤ 3 / 4) :
    |normalizedBetaSmoothCorrelation t k u -
      betaD t k * limitingCorrelationIntegral t (-Real.cos u)| ≤ (53 / 10) * ((1 - t) / k) := by
  exact abs_smooth_error_le_on_middle_arc ht ht₁ (by omega : 111 ≤ k) hu huπ hc

private theorem angle_le_of_three_quarters_le_cos {u : ℝ} (huπ : u ≤ Real.pi)
    (hc : 3 / 4 ≤ Real.cos u) : u ≤ 73 / 100 := by
  exact angle_le_short_arc_of_cos_ge huπ hc

private theorem normalizedBetaOscillatoryAtZero_lt_of_cos_ge {t u : ℝ}
    (ht : 0 < t) (ht₁ : t < 1) {k : ℕ} (hk : 115 ≤ k)
    (hu : 0 < u) (huπ : u < Real.pi) (hc : -(3 / 4) ≤ Real.cos u) :
    normalizedBetaOscillatoryAtZero t k < normalizedBetaOscillatory t k u := by
  exact normalizedBetaOscillatoryAtZero_lt_of_cos_ge_of_short_arc ht ht₁ (by omega : 111 ≤ k)
    hu huπ hc (angle_le_of_three_quarters_le_cos huπ.le)

private theorem smooth_gain_of_error_bound {t x b c D : ℝ} {k : ℕ}
    (ht : 0 < t) (ht₁ : t < 1) (hk : 115 ≤ k) (hx : -1 < x)
    (hb : 0 ≤ b) (hbudget : c ≤ 115 * ((116 / 117) * b - 10033 / 13455000))
    (hcoef : 0 ≤ (116 / 117) * b - 10033 / 13455000)
    (hsec : b * (1 - t) ≤
      (limitingCorrelationIntegral t x - limitingCorrelationIntegral t (-1)) / (x + 1))
    (hD : |D| ≤ c * ((1 - t) / (k : ℝ)) * (x + 1)) :
    (10033 / 13455000) * (1 - t) * (x + 1) ≤
      betaD t k * (limitingCorrelationIntegral t x - limitingCorrelationIntegral t (-1)) + D := by
  exact smooth_gain_from_secant ht ht₁ hk (by norm_num) hx (by norm_num)
    hb hbudget hcoef hsec hD

private theorem normalizedBetaSmoothCorrelation_sub_endpoint_ge {t u : ℝ} (ht : 0 < t)
    (ht₁ : t < 1) {k : ℕ} (hk : 115 ≤ k) (hu : 0 < u) (huπ : u < Real.pi)
    (hcos : -(3 / 4) ≤ Real.cos u) :
    (10033 / 13455000) * (1 - t) * (1 - Real.cos u) ≤
      normalizedBetaSmoothCorrelation t k u -
        (betaD t k * limitingCorrelationIntegral t (-1) + normalizedBetaSmoothErrorAtZero t k) := by
  have hk₁₁₁ : 111 ≤ k := by omega
  refine smooth_gain_on_left_middle ht ht₁ hk₁₁₁ hu huπ hcos
    (smooth_error_endpoint_bound ht ht₁ hk).le ?_
    (abs_smooth_error_le_of_nonneg_x ht ht₁ hk hu huπ)
    (fun hx hb hbudget hcoef hsec hD => smooth_gain_of_error_bound ht ht₁ hk hx hb hbudget hcoef hsec hD)
    (middleSecant := 1699 / 20000) (by norm_num)
    (by constructor <;> norm_num) (by constructor <;> norm_num) (by norm_num) (by norm_num)
  intro x hx hx' hξ₀
  have hsec := limiting_secant_reflection_with_correction ht ht₁ hx hx'
  have hb : (1699 / 20000 : ℝ) ≤ 19 / 240 + (3 * (x + 1) / 4) *
      (118129 / 2025000 - 8761331 / 318937500) := by linarith only [hξ₀]
  exact (mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr ht₁.le)).trans hsec

private theorem Q_div_eq_smooth_add_oscillatory {t u : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : Odd k) (hu : 0 < u) (huπ : u < Real.pi) :
    (Q (1 + t) (k + 2)).eval (-Real.cos u) /
      (normalizer (1 + t) (k + 2) ^ 2 * t * betaRho t k) =
        normalizedBetaSmoothCorrelation t k u / betaRho t k + normalizedBetaOscillatory t k u := by
  exact Q_div_eq_smooth_add_oscillatory_on_arc ht ht₁ hk hu huπ

private theorem Q_div_at_endpoint_eq {t : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 115 ≤ k) (hkOdd : Odd k) :
    (Q (1 + t) (k + 2)).eval (-1) / (normalizer (1 + t) (k + 2) ^ 2 * t * betaRho t k) =
      (betaD t k * limitingCorrelationIntegral t (-1) + normalizedBetaSmoothErrorAtZero t k) /
        betaRho t k + normalizedBetaOscillatoryAtZero t k := by
  exact Q_div_at_endpoint_eq_of_oscillatory_limit ht ht₁ (by omega) hkOdd
    (oscillatory_endpoint_limit ht ht₁ hk)

/-- For odd degree at least 117, the endpoint gap has a quantitative lower bound
on `[-1, 3/4]`, positive away from the left endpoint. -/
theorem endpoint_minimum_left_middle_of_odd_degree_ge_117 {t x : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 115 ≤ k) (hkOdd : Odd k) (hx : -1 ≤ x) (hx' : x ≤ 3 / 4) :
    (Q (1 + t) (k + 2)).eval (-1) ≤ (Q (1 + t) (k + 2)).eval x ∧
      (-1 < x → (Q (1 + t) (k + 2)).eval (-1) < (Q (1 + t) (k + 2)).eval x) ∧
      normalizer (1 + t) (k + 2) ^ 2 * t * (1 - t) * (x + 1) * (10033 / 13455000) ≤
        (Q (1 + t) (k + 2)).eval x - (Q (1 + t) (k + 2)).eval (-1) := by
  exact endpoint_minimum_left_middle_of_normalized_gain ht ht₁ hx hx' (by norm_num)
    (Q_div_eq_smooth_add_oscillatory ht ht₁ hkOdd) (Q_div_at_endpoint_eq ht ht₁ hk hkOdd)
    (normalizedBetaSmoothCorrelation_sub_endpoint_ge ht ht₁ hk)
    (fun hu huπ hc => (normalizedBetaOscillatoryAtZero_lt_of_cos_ge ht ht₁ hk hu huπ hc).le)

/-- For odd degree at least `131`, the Dencil polynomial correlation has its
strict minimum at the left endpoint throughout `[-1, 3/4]`. -/
theorem endpoint_minimum_left_middle_of_large_odd_degree {t x : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 129 ≤ k) (hkOdd : Odd k) (hx : -1 ≤ x) (hx' : x ≤ 3 / 4) :
    (Q (1 + t) (k + 2)).eval (-1) ≤ (Q (1 + t) (k + 2)).eval x ∧
      (-1 < x → (Q (1 + t) (k + 2)).eval (-1) < (Q (1 + t) (k + 2)).eval x) := by
  obtain ⟨hle, hlt, _⟩ := endpoint_minimum_left_middle_of_odd_degree_ge_117 ht ht₁
    (by omega : 115 ≤ k) hkOdd hx hx'
  exact ⟨hle, hlt⟩

end

end D5.S3.Analytic.Polynomial.DencilEndpointMinimum
