/- GID: D5/S3/Weil/Mertens/IntegratedExplicit/ZeroDigits/AnalyticOccurrenceWindow
   generality: G
   mirror-B: D5/B/S3/Weil/Mertens/IntegratedExplicit/ZeroDigits/AnalyticOccurrenceWindow
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Use the normalized kernel on the analytic-order occurrence windows. -/
import D5.S3.Weil.Mertens.IntegratedExplicit.ZeroDigits.NormalizedPositiveFrequencyKernel
import D5.S3.Weil.Mertens.IntegratedExplicit.ZeroDigits.AnalyticOccurrenceParameters

open MeasureTheory Set
open D5.S3.Weil.Mertens.IntegratedExplicit.ZeroTests.RestrictedZeroTest (archimedeanKernel)
open private cosineTransformFixed from D5.S3.Weil.Mertens.IntegratedExplicit.ZeroDigits.CenteredCosine

set_option autoImplicit false

noncomputable section

namespace Hyman40234

/-- The centered integrated formula controls the sharp window on the analytic-order fibers. -/
theorem analytic_occurrence_window_of_integrated_explicit_formula :
    ∃ (κ : ℝ → ℝ) (C : ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) κ ∧ Function.Even κ ∧ κ 0 = 1 ∧
      tsupport κ ⊆ Ioo (-Real.log 2) (Real.log 2) ∧
      (∀ s, 0 ≤ frequencyKernel κ s) ∧
      Integrable (fun s => frequencyKernel κ s * (1 + |s|) ^ 2) ∧
      (∫ s, frequencyKernel κ s) = 1 ∧ 0 ≤ C ∧
      ∀ {T a b : ℝ}, 0 < a → a ≤ b → b ≤ T →
      |(∫ y in Ico a b,
          (∫ t, frequencyKernel κ (0 - t) ∂analyticOrdinateMeasure) +
            (∫ u in Ioi (0 : ℝ), (Real.exp (u / 2) - archimedeanKernel u) *
              (κ u * (Real.cos (y * u) - 1))) / Real.pi) -
          positiveAnalyticOrdinateMeasure.real (Ico a b)| ≤
        C * Real.log (2 + T) := by
  obtain ⟨g, κ, W, _, _, _, _, hκ, _, he, hzero, hs, hW, _, hW₀, hmass, hmom⟩ :=
    exists_normalized_autocorrelation
  have hd : 0 < 2 * Real.pi := by positivity
  have hfreq (s : ℝ) : frequencyKernel κ s = W s / (2 * Real.pi) := by
    rw [hW, frequencyKernel]
  have h₀ (s : ℝ) : 0 ≤ frequencyKernel κ s := by
    rw [hfreq]
    exact div_nonneg (hW₀ s) hd.le
  have hi : Integrable (fun s => frequencyKernel κ s * (1 + |s|) ^ 2) := by
    simp_rw [hfreq, div_mul_eq_mul_div]
    exact hmom.div_const _
  have h₁ : (∫ s, frequencyKernel κ s) = 1 := by
    simp_rw [hfreq, integral_div, hmass, div_self hd.ne']
  obtain ⟨D, hD, hwin⟩ := sharp_positive_window_of_integrated_explicit_formula
  let C := 2 * D * (∫ s, frequencyKernel κ s * (1 + |s|) ^ 2)
  refine ⟨κ, C, hκ, he, hzero, hs, h₀, hi, h₁, ?_, ?_⟩
  · exact mul_nonneg (mul_nonneg (by norm_num) hD) (integral_nonneg fun s => mul_nonneg (h₀ s) (sq_nonneg _))
  · intro T a b ha hab hb
    rw [analyticOrdinateMeasure_eq, positiveAnalyticOrdinateMeasure_eq]
    exact hwin ha hab hb (hκ.of_le (by norm_num)) he hs h₀ hi h₁

end Hyman40234
