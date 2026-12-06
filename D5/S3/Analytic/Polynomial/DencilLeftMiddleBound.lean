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
import all D5.S3.Analytic.Polynomial.DencilSmoothDisk
import all D5.S3.Analytic.Polynomial.DencilOscillatoryCoefficients
import all D5.S3.Analytic.Polynomial.DencilOscillatoryComparison
import all D5.S3.Analytic.Polynomial.DencilSmoothEndpoint
import all D5.S3.Analytic.Polynomial.DencilLimitingSecant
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
  let n : ℝ := (k : ℝ) + 2
  have hkR : (115 : ℝ) ≤ k := by exact_mod_cast hk
  have hn : 117 ≤ n := by dsimp [n]; linarith
  have hn₀ : 0 < n := by linarith
  have hn₃ : (117 : ℝ)^3 ≤ n^3 := by gcongr
  by_cases hleft : 3 / 4 ≤ Real.cos u
  · have hshort := angle_le_of_three_quarters_le_cos huπ.le hleft
    apply sub_pos.mp
    rcases le_total u (2 / (n + t)) with h | h
    · refine (mul_pos (sq_pos_of_pos hu) ?_).trans_le
        (first_short_arc_gain ht ht₁ hk hu h)
      have h1 : (7 / 50 : ℝ) ≤ (29 / 1000) * n - 13 / 4 := by linarith
      have h2 := mul_le_mul_of_nonneg_right h1 hn₀.le
      have h3 : (5 : ℝ) / n ^ 3 ≤ 5 / 117 ^ 3 := by gcongr
      nlinarith only [hn, h2, h3]
    · refine lt_of_lt_of_le ?_
        (second_short_arc_gain ht ht₁ hk h hshort)
      have h1 : (12 : ℝ) / n ≤ 12 / 117 := by gcongr
      have h2 : (5 / 2 : ℝ) / n ^ 3 ≤ (5 / 2) / 117 ^ 3 := by gcongr
      linarith
  · have h := middle_arc_gain ht ht₁ hk hu huπ
      (abs_le.mpr ⟨hc, le_of_not_ge hleft⟩)
    linarith only [h]

private theorem smooth_gain_of_error_bound {t x b c D : ℝ} {k : ℕ}
    (ht : 0 < t) (ht₁ : t < 1) (hk : 115 ≤ k) (hx : -1 < x)
    (hb : 0 ≤ b) (hbudget : c ≤ 115 * ((116 / 117) * b - 10033 / 13455000))
    (hcoef : 0 ≤ (116 / 117) * b - 10033 / 13455000)
    (hsec : b * (1 - t) ≤
      (limitingCorrelationIntegral t x - limitingCorrelationIntegral t (-1)) / (x + 1))
    (hD : |D| ≤ c * ((1 - t) / (k : ℝ)) * (x + 1)) :
    (10033 / 13455000) * (1 - t) * (x + 1) ≤
      betaD t k * (limitingCorrelationIntegral t x - limitingCorrelationIntegral t (-1)) + D := by
  have hξ : 0 < x + 1 := by linarith
  have hδ : 0 ≤ 1 - t := sub_nonneg.mpr ht₁.le
  have hkR : (115 : ℝ) ≤ k := by exact_mod_cast hk
  have hk₀ : 0 < (k : ℝ) := by linarith
  have hd : (116 / 117 : ℝ) ≤ betaD t k := by
    refine le_trans ?_ (beta_normalizer_bounds t ht ht₁ k).1.le
    apply (le_div_iff₀ (by positivity)).mpr
    linarith
  have hs := (le_div_iff₀ hξ).mp hsec
  have hmain : (116 / 117) * (b * (1 - t) * (x + 1)) ≤
      betaD t k * (limitingCorrelationIntegral t x - limitingCorrelationIntegral t (-1)) :=
    mul_le_mul hd hs (by positivity) (by linarith)
  have hc : c / (k : ℝ) ≤ (116 / 117) * b - 10033 / 13455000 := by
    apply (div_le_iff₀ hk₀).mpr
    rw [mul_comm]
    exact hbudget.trans (mul_le_mul_of_nonneg_right hkR hcoef)
  have herr := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hδ) hξ.le
  have herr' : c * ((1 - t) / (k : ℝ)) * (x + 1) ≤
      ((116 / 117) * b - 10033 / 13455000) * (1 - t) * (x + 1) := by
    simpa only [div_mul_eq_mul_div, mul_div_assoc, mul_right_comm c] using herr
  have h := (abs_le.mp (hD.trans herr')).1
  linear_combination hmain + h

private theorem normalizedBetaSmoothCorrelation_sub_endpoint_ge {t u : ℝ} (ht : 0 < t)
    (ht₁ : t < 1) {k : ℕ} (hk : 115 ≤ k) (hu : 0 < u) (huπ : u < Real.pi)
    (hcos : -(3 / 4) ≤ Real.cos u) :
    (10033 / 13455000) * (1 - t) * (1 - Real.cos u) ≤
      normalizedBetaSmoothCorrelation t k u -
        (betaD t k * limitingCorrelationIntegral t (-1) + normalizedBetaSmoothErrorAtZero t k) := by
  let x := -Real.cos u
  let e := (1 - t) / (k : ℝ)
  let Δ := normalizedBetaSmoothCorrelation t k u - betaD t k * limitingCorrelationIntegral t x
  let Δ₀ := normalizedBetaSmoothErrorAtZero t k
  have hx : -1 < x := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl huπ.le hu
    rw [Real.cos_zero] at h
    exact neg_lt_neg h
  have hx' : x < 1 := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi hu.le le_rfl huπ
    rw [Real.cos_pi] at h
    linarith [show x = -Real.cos u from rfl]
  have hξ : x + 1 = 1 - Real.cos u := by dsimp [x]; ring
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hsec := (limitingCorrelationIntegral_secant_explicit ht ht₁ hx hx').1
  have hz : |Δ₀| ≤ (94 / 100) * e := (smooth_error_endpoint_bound ht ht₁ hk).le
  have hmargin : (10033 / 13455000) * (1 - t) * (x + 1) ≤
      betaD t k * (limitingCorrelationIntegral t x - limitingCorrelationIntegral t (-1)) +
        (Δ - Δ₀) := by
    by_cases hleft : x ≤ -(3 / 4)
    · have hsmall := angle_le_of_three_quarters_le_cos huπ.le (by dsimp [x] at hleft; linarith)
      apply smooth_gain_of_error_bound ht ht₁ hk hx (b := 19 / 240) (c := 41 / 5)
        (by norm_num) (by norm_num) (by norm_num) hsec
      rw [hξ]
      exact smooth_error_sub_endpoint_bound ht ht₁ hk hu hsmall
    · have hleft' : -(3 / 4) ≤ x := (le_of_not_ge hleft)
      by_cases hneg : x ≤ 0
      · obtain ⟨hC₁, hC₂⟩ :=
          smooth_error_real_arc_bounds ht ht₁ hk hu huπ hleft' hneg
        by_cases hhalf : x ≤ -(1 / 2)
        · have hξ₀ : 1 / 4 ≤ x + 1 := by linarith
          have hD := (abs_sub Δ Δ₀).trans (add_le_add (hC₁ hhalf).le hz)
          have hsec' := limiting_secant_reflection_with_correction ht ht₁ hx hx'
          have hb : (1699 / 20000 : ℝ) ≤ 19 / 240 + (3 * (x + 1) / 4) *
              (118129 / 2025000 - 8761331 / 318937500) := by linarith only [hξ₀]
          apply smooth_gain_of_error_bound ht ht₁ hk hx (b := 1699 / 20000) (c := 48 / 5)
            (by norm_num) (by norm_num) (by norm_num)
            ((mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr ht₁.le)).trans hsec')
          calc
            _ ≤ (12 / 5) * e := by linarith
            _ ≤ _ := by nlinarith only [mul_nonneg he (show 0 ≤ x + 1 - 1 / 4 by linarith)]
        · have hξ₀ : 1 / 2 ≤ x + 1 := by linarith
          have hD := (abs_sub Δ Δ₀).trans (add_le_add (hC₂ (le_of_not_ge hhalf)).le hz)
          apply smooth_gain_of_error_bound ht ht₁ hk hx (b := 19 / 240) (c := 548 / 100)
            (by norm_num) (by norm_num) (by norm_num) hsec
          calc
            _ ≤ (274 / 100) * e := by linarith
            _ ≤ _ := by nlinarith only [mul_nonneg he (show 0 ≤ x + 1 - 1 / 2 by linarith)]
      · have hc : |Real.cos u| ≤ 3 / 4 := abs_le.mpr ⟨hcos, by dsimp [x] at hneg; linarith⟩
        have hD := (abs_sub Δ Δ₀).trans
          (add_le_add (abs_smooth_error_le_of_nonneg_x ht ht₁ hk hu huπ hc) hz)
        apply smooth_gain_of_error_bound ht ht₁ hk hx (b := 19 / 240) (c := 624 / 100)
          (by norm_num) (by norm_num) (by norm_num) hsec
        calc
          _ ≤ (624 / 100) * e := by linarith
          _ ≤ _ := by nlinarith only [mul_nonneg he (show 0 ≤ x by exact le_of_not_ge hneg)]
  rw [← hξ]
  dsimp only [Δ, Δ₀] at hmargin
  linarith only [hmargin]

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
  rcases hx.eq_or_lt with rfl | hx
  · exact ⟨le_rfl, fun h => (lt_irrefl _ h).elim, by simp⟩
  let u := Real.arccos (-x)
  have hcos : Real.cos u = -x :=
    Real.cos_arccos (by linarith) (by linarith)
  have hu : 0 < u := Real.arccos_pos.mpr (by linarith)
  have huπ : u < Real.pi := Real.arccos_lt_pi.mpr (by linarith)
  have hcos' : -(3 / 4) ≤ Real.cos u := by rw [hcos]; linarith
  have hρ := (beta_normalizer_bounds t ht ht₁ k).2.2.1
  have hA : 0 < normalizer (1 + t) (k + 2) := by
    unfold normalizer
    push_cast
    rw [show 1 + t + ((k : ℝ) + 2) - 1 = t + k + 2 by ring]
    positivity
  let scale := normalizer (1 + t) (k + 2) ^ 2 * t * betaRho t k
  have hScale : 0 < scale := by dsimp [scale]; positivity
  have hC := normalizedBetaSmoothCorrelation_sub_endpoint_ge ht ht₁ hk hu huπ hcos'
  rw [hcos, sub_neg_eq_add, add_comm 1 x] at hC
  have hO := normalizedBetaOscillatoryAtZero_lt_of_cos_ge ht ht₁ hk hu huπ hcos'
  have hNormalized : ((10033 / 13455000) * (1 - t) * (x + 1)) / betaRho t k ≤
      ((Q (1 + t) (k + 2)).eval x - (Q (1 + t) (k + 2)).eval (-1)) / scale := by
    have hEval := Q_div_eq_smooth_add_oscillatory ht ht₁ hkOdd hu huπ
    rw [hcos, neg_neg] at hEval
    dsimp only [scale]
    rw [sub_div, hEval, Q_div_at_endpoint_eq ht ht₁ hk hkOdd]
    have hSmooth := div_le_div_of_nonneg_right hC hρ.le
    rw [sub_div] at hSmooth
    linarith only [hSmooth, hO]
  have hGap : normalizer (1 + t) (k + 2) ^ 2 * t * (1 - t) * (x + 1) * (10033 / 13455000) ≤
      (Q (1 + t) (k + 2)).eval x - (Q (1 + t) (k + 2)).eval (-1) := calc
    _ = ((10033 / 13455000) * (1 - t) * (x + 1)) / betaRho t k * scale := by
      dsimp only [scale]
      field_simp [hρ.ne'] <;> ring
    _ ≤ _ := (le_div_iff₀ hScale).mp hNormalized
  have hξ : 0 < x + 1 := by linarith
  have hStrict := sub_pos.mp ((by positivity : 0 <
    normalizer (1 + t) (k + 2) ^ 2 * t * (1 - t) * (x + 1) * (10033 / 13455000)).trans_le hGap)
  exact ⟨hStrict.le, fun _ => hStrict, hGap⟩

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
