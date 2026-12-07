/- GID: D5/S3/Analytic/Polynomial/DencilLeftMiddleComparison
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Smooth and oscillatory comparison through three quarters. -/

module

import D5.S3.Analytic.Polynomial.DencilNormalizedCorrelation
import all D5.S3.Analytic.Polynomial.DencilSmoothCorrelation
import all D5.S3.Analytic.Polynomial.DencilSmoothDisk
import all D5.S3.Analytic.Polynomial.DencilOscillatoryCoefficients
import all D5.S3.Analytic.Polynomial.DencilOscillatoryComparison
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
The local secant and error estimates give a smooth gain on four intervals.
An oscillatory gain on the same domain lets us transport the bound to the polynomial.
-/

open Polynomial

namespace D5.S3.Analytic.Polynomial.DencilEndpointMinimum

noncomputable section

private theorem normalizedBetaOscillatoryAtZero_lt_of_cos_ge_of_short_arc {t u : ℝ}
    (ht : 0 < t) (ht₁ : t < 1) {k : ℕ} (hk : 111 ≤ k)
    (hu : 0 < u) (huπ : u < Real.pi) (hc : -(3 / 4) ≤ Real.cos u)
    (hshort : 3 / 4 ≤ Real.cos u → u ≤ 73 / 100) :
    normalizedBetaOscillatoryAtZero t k < normalizedBetaOscillatory t k u := by
  let n : ℝ := (k : ℝ) + 2
  have hkR : (111 : ℝ) ≤ k := by exact_mod_cast hk
  have hn : 113 ≤ n := by dsimp [n]; linarith
  have hn₀ : 0 < n := by linarith
  by_cases hleft : 3 / 4 ≤ Real.cos u
  · apply sub_pos.mp
    rcases le_total u (2 / (n + t)) with h | h
    · refine (mul_pos (sq_pos_of_pos hu) ?_).trans_le
        (first_short_arc_gain_ge_113 ht ht₁ hk hu h)
      have h1 : (2 / 100 : ℝ) ≤ (29 / 1000) * n - 13 / 4 := by linarith
      have h2 := mul_le_mul_of_nonneg_right h1 hn₀.le
      have h3 : (5 : ℝ) / n ^ 3 ≤ 5 / 113 ^ 3 := by gcongr
      nlinarith only [hn, h2, h3]
    · refine lt_of_lt_of_le ?_
        (second_short_arc_gain_ge_113 ht ht₁ hk h (hshort hleft))
      have h1 : (12 : ℝ) / n ≤ 12 / 113 := by gcongr
      have h2 : (5 / 2 : ℝ) / n ^ 3 ≤ (5 / 2) / 113 ^ 3 := by gcongr
      linarith
  · have h := middle_arc_gain ht ht₁ (by omega : 75 ≤ k) hu huπ
      (abs_le.mpr ⟨hc, le_of_not_ge hleft⟩)
    linarith only [h]

private theorem smooth_gain_from_secant {t x b c D d margin : ℝ} {k kMin : ℕ}
    (ht : 0 < t) (ht₁ : t < 1) (hk : kMin ≤ k) (hkMin : 0 < kMin) (hx : -1 < x)
    (hd : d ≤ ((kMin : ℝ) + 1) / ((kMin : ℝ) + 2))
    (hb : 0 ≤ b) (hbudget : c ≤ kMin * (d * b - margin)) (hcoef : 0 ≤ d * b - margin)
    (hsec : b * (1 - t) ≤
      (limitingCorrelationIntegral t x - limitingCorrelationIntegral t (-1)) / (x + 1))
    (hD : |D| ≤ c * ((1 - t) / (k : ℝ)) * (x + 1)) :
    margin * (1 - t) * (x + 1) ≤
      betaD t k * (limitingCorrelationIntegral t x - limitingCorrelationIntegral t (-1)) + D := by
  have hξ : 0 < x + 1 := by linarith
  have hδ : 0 ≤ 1 - t := sub_nonneg.mpr ht₁.le
  have hkR : (kMin : ℝ) ≤ k := by exact_mod_cast hk
  have hk₀ : 0 < (k : ℝ) := by exact_mod_cast hkMin.trans_le hk
  have hd' : d ≤ betaD t k := by
    refine hd.trans (le_trans ?_ (beta_normalizer_bounds t ht ht₁ k).1.le)
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [hkR]
  have hs := (le_div_iff₀ hξ).mp hsec
  have hmain : d * (b * (1 - t) * (x + 1)) ≤
      betaD t k * (limitingCorrelationIntegral t x - limitingCorrelationIntegral t (-1)) :=
    mul_le_mul hd' hs (by positivity) (by unfold betaD; positivity)
  have hc : c / (k : ℝ) ≤ d * b - margin := by
    apply (div_le_iff₀ hk₀).mpr
    rw [mul_comm]
    exact hbudget.trans (mul_le_mul_of_nonneg_right hkR hcoef)
  have herr := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hδ) hξ.le
  have herr' : c * ((1 - t) / (k : ℝ)) * (x + 1) ≤
      (d * b - margin) * (1 - t) * (x + 1) := by
    simpa only [div_mul_eq_mul_div, mul_div_assoc, mul_right_comm c] using herr
  have h := (abs_le.mp (hD.trans herr')).1
  linear_combination hmain + h

private theorem smooth_gain_on_left_middle {t u d margin endpointError middleSecant : ℝ}
    (ht : 0 < t) (ht₁ : t < 1) {k kMin : ℕ} (hk : 111 ≤ k)
    (hu : 0 < u) (huπ : u < Real.pi) (hcos : -(3 / 4) ≤ Real.cos u)
    (hz : |normalizedBetaSmoothErrorAtZero t k| ≤ endpointError * ((1 - t) / (k : ℝ)))
    (hMiddleSecant : ∀ {x : ℝ}, -1 < x → x < 1 → 1 / 4 ≤ x + 1 →
      middleSecant * (1 - t) ≤
        (limitingCorrelationIntegral t x - limitingCorrelationIntegral t (-1)) / (x + 1))
    (hNonnegError : |Real.cos u| ≤ 3 / 4 →
      |normalizedBetaSmoothCorrelation t k u -
        betaD t k * limitingCorrelationIntegral t (-Real.cos u)| ≤
          (53 / 10) * ((1 - t) / (k : ℝ)))
    (hGain : ∀ {x b c D : ℝ}, -1 < x → 0 ≤ b →
      c ≤ kMin * (d * b - margin) → 0 ≤ d * b - margin →
      b * (1 - t) ≤
        (limitingCorrelationIntegral t x - limitingCorrelationIntegral t (-1)) / (x + 1) →
      |D| ≤ c * ((1 - t) / (k : ℝ)) * (x + 1) →
      margin * (1 - t) * (x + 1) ≤
        betaD t k * (limitingCorrelationIntegral t x - limitingCorrelationIntegral t (-1)) + D)
    (hMiddleSecant₀ : 0 ≤ middleSecant)
    (hShort : 0 ≤ d * (19 / 240) - margin ∧
      41 / 5 ≤ kMin * (d * (19 / 240) - margin))
    (hOuter : 0 ≤ d * middleSecant - margin ∧
      4 * (73 / 50 + endpointError) ≤ kMin * (d * middleSecant - margin))
    (hInner : 2 * (9 / 5 + endpointError) ≤ kMin * (d * (19 / 240) - margin))
    (hRight : 53 / 10 + endpointError ≤ kMin * (d * (19 / 240) - margin)) :
    margin * (1 - t) * (1 - Real.cos u) ≤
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
  have he : 0 < e := div_pos (sub_pos.mpr ht₁) (by positivity)
  have hz₀ : 0 ≤ endpointError := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hz) he
  have hsec := (limitingCorrelationIntegral_secant_explicit ht ht₁ hx hx').1
  have scaleError {bound slope : ℝ} (hD : |Δ - Δ₀| ≤ bound * e)
      (hscale : bound ≤ slope * (x + 1)) : |Δ - Δ₀| ≤ slope * e * (x + 1) := by
    calc
      _ ≤ bound * e := hD
      _ ≤ (slope * (x + 1)) * e := mul_le_mul_of_nonneg_right hscale he.le
      _ = _ := mul_right_comm _ _ _
  have hmargin : margin * (1 - t) * (x + 1) ≤
      betaD t k * (limitingCorrelationIntegral t x - limitingCorrelationIntegral t (-1)) +
        (Δ - Δ₀) := by
    by_cases hleft : x ≤ -(3 / 4)
    · have hsmall := angle_le_short_arc_of_cos_ge huπ.le (by dsimp [x] at hleft; linarith)
      apply hGain hx (b := 19 / 240) (c := 41 / 5) (by norm_num) hShort.2 hShort.1 hsec
      rw [hξ]
      exact smooth_error_sub_endpoint_bound_ge_113 ht ht₁ hk hu hsmall
    · have hleft' : -(3 / 4) ≤ x := le_of_not_ge hleft
      by_cases hneg : x ≤ 0
      · obtain ⟨hC₁, hC₂⟩ :=
          smooth_error_real_arc_bounds ht ht₁ (by omega : 75 ≤ k) hu huπ hleft' hneg
        by_cases hhalf : x ≤ -(1 / 2)
        · have hD := (abs_sub Δ Δ₀).trans (add_le_add (hC₁ hhalf).le hz)
          rw [← add_mul] at hD
          have hsec' := hMiddleSecant hx hx' (by linarith : 1 / 4 ≤ x + 1)
          apply hGain hx hMiddleSecant₀ hOuter.2 hOuter.1 hsec'
          apply scaleError hD
          have hbound : 0 ≤ 73 / 50 + endpointError := by positivity
          nlinarith only [mul_nonneg hbound (show 0 ≤ x + 1 - 1 / 4 by linarith)]
        · have hD := (abs_sub Δ Δ₀).trans (add_le_add (hC₂ (le_of_not_ge hhalf)).le hz)
          rw [← add_mul] at hD
          apply hGain hx (b := 19 / 240) (by norm_num) hInner hShort.1 hsec
          apply scaleError hD
          have hbound : 0 ≤ 9 / 5 + endpointError := by positivity
          nlinarith only [mul_nonneg hbound (show 0 ≤ x + 1 - 1 / 2 by linarith)]
      · have hc : |Real.cos u| ≤ 3 / 4 := abs_le.mpr ⟨hcos, by dsimp [x] at hneg; linarith⟩
        have hD := (abs_sub Δ Δ₀).trans (add_le_add (hNonnegError hc) hz)
        rw [← add_mul] at hD
        apply hGain hx (b := 19 / 240) (by norm_num) hRight hShort.1 hsec
        apply scaleError hD
        have hbound : 0 ≤ 53 / 10 + endpointError := by positivity
        nlinarith only [mul_nonneg hbound (show 0 ≤ x by exact le_of_not_ge hneg)]
  rw [← hξ]
  dsimp only [Δ, Δ₀] at hmargin
  linarith only [hmargin]

private theorem endpoint_minimum_left_middle_of_normalized_gain {t x margin : ℝ}
    (ht : 0 < t) (ht₁ : t < 1) {k : ℕ} (hx : -1 ≤ x) (hx' : x ≤ 3 / 4)
    (hMargin : 0 < margin)
    (hArc : ∀ {u : ℝ}, 0 < u → u < Real.pi →
      (Q (1 + t) (k + 2)).eval (-Real.cos u) /
        (normalizer (1 + t) (k + 2) ^ 2 * t * betaRho t k) =
          normalizedBetaSmoothCorrelation t k u / betaRho t k + normalizedBetaOscillatory t k u)
    (hEndpoint :
      (Q (1 + t) (k + 2)).eval (-1) / (normalizer (1 + t) (k + 2) ^ 2 * t * betaRho t k) =
        (betaD t k * limitingCorrelationIntegral t (-1) + normalizedBetaSmoothErrorAtZero t k) /
          betaRho t k + normalizedBetaOscillatoryAtZero t k)
    (hSmoothGain : ∀ {u : ℝ}, 0 < u → u < Real.pi → -(3 / 4) ≤ Real.cos u →
      margin * (1 - t) * (1 - Real.cos u) ≤ normalizedBetaSmoothCorrelation t k u -
        (betaD t k * limitingCorrelationIntegral t (-1) + normalizedBetaSmoothErrorAtZero t k))
    (hOscGain : ∀ {u : ℝ}, 0 < u → u < Real.pi → -(3 / 4) ≤ Real.cos u →
      normalizedBetaOscillatoryAtZero t k ≤ normalizedBetaOscillatory t k u) :
    (Q (1 + t) (k + 2)).eval (-1) ≤ (Q (1 + t) (k + 2)).eval x ∧
      (-1 < x → (Q (1 + t) (k + 2)).eval (-1) < (Q (1 + t) (k + 2)).eval x) ∧
      normalizer (1 + t) (k + 2) ^ 2 * t * (1 - t) * (x + 1) * margin ≤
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
  have hC := hSmoothGain hu huπ hcos'
  rw [hcos, sub_neg_eq_add, add_comm 1 x] at hC
  have hO := hOscGain hu huπ hcos'
  have hNormalized : (margin * (1 - t) * (x + 1)) / betaRho t k ≤
      ((Q (1 + t) (k + 2)).eval x - (Q (1 + t) (k + 2)).eval (-1)) / scale := by
    have hEval := hArc hu huπ
    rw [hcos, neg_neg] at hEval
    dsimp only [scale]
    rw [sub_div, hEval, hEndpoint]
    have hSmooth := div_le_div_of_nonneg_right hC hρ.le
    rw [sub_div] at hSmooth
    linarith only [hSmooth, hO]
  have hGap : normalizer (1 + t) (k + 2) ^ 2 * t * (1 - t) * (x + 1) * margin ≤
      (Q (1 + t) (k + 2)).eval x - (Q (1 + t) (k + 2)).eval (-1) := calc
    _ = (margin * (1 - t) * (x + 1)) / betaRho t k * scale := by
      dsimp only [scale]
      field_simp [hρ.ne']
    _ ≤ _ := (le_div_iff₀ hScale).mp hNormalized
  have hξ : 0 < x + 1 := by linarith
  have hStrict := sub_pos.mp ((by positivity : 0 <
    normalizer (1 + t) (k + 2) ^ 2 * t * (1 - t) * (x + 1) * margin).trans_le hGap)
  exact ⟨hStrict.le, fun _ => hStrict, hGap⟩


end

end D5.S3.Analytic.Polynomial.DencilEndpointMinimum
