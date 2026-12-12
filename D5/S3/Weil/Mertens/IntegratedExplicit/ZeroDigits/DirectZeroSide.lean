/- GID: D5/S3/Weil/Mertens/IntegratedExplicit/ZeroDigits/DirectZeroSide
   generality: I
   mirror-B: D5/B/S3/Weil/Mertens/IntegratedExplicit/ZeroDigits/DirectZeroSide
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The inclusive zero-digit limit from the integrated explicit formula. -/
import D5.S3.Weil.Mertens.IntegratedExplicit.ZeroDigits.AnalyticOccurrenceWindow
import D5.S3.Weil.Mertens.IntegratedExplicit.ZeroDigits.InclusiveDigitLimit

open Filter MeasureTheory Set Topology

set_option autoImplicit false

noncomputable section

namespace Hyman40234

/-- The half-open digit windows and the possible inclusive cutoff atom, counted
on the analytic-order occurrence type. -/
def inclusiveAnalyticZeroDigitCount (d k : ℕ) : ℝ :=
  (∑ j ∈ Finset.range k, positiveAnalyticOrdinateMeasure.real
    (Ico ((d : ℝ) * (10 : ℝ)^j) ((d + 1 : ℝ) * (10 : ℝ)^j))) +
  Hyman.weight d ((10 : ℝ)^k) * positiveAnalyticOrdinateMeasure.real {((10 : ℝ)^k)}

theorem inclusiveAnalyticZeroDigitCount_eq_measure :
    let count := fun p : ℕ × ℕ => inclusiveAnalyticZeroDigitCount p.1 p.2
    ∀ {d : ℕ}, 1 ≤ d → d ≤ 9 → ∀ k : ℕ,
      count (d, k) =
        positiveAnalyticOrdinateMeasure.real (Hyman.digitSet d ∩ Icc 1 ((10 : ℝ)^k)) := by
  intro _count d hd hd' k
  change inclusiveAnalyticZeroDigitCount d k =
    positiveAnalyticOrdinateMeasure.real (Hyman.digitSet d ∩ Icc 1 ((10 : ℝ)^k))
  simpa only [inclusiveZeroDigitCount, strictZeroDigitCount, inclusiveAnalyticZeroDigitCount,
    positiveAnalyticOrdinateMeasure_eq] using inclusiveZeroDigitCount_eq_measure hd hd' k

/-- Hyman's inclusive zero-side limit derived from the centered integrated explicit formula. -/
theorem actual_zero_decimal_limit_from_integrated_explicit_formula :
    let count := fun p : ℕ × ℕ => inclusiveAnalyticZeroDigitCount p.1 p.2
    ∀ {d : ℕ}, 1 ≤ d → d ≤ 9 →
    Tendsto (fun k : ℕ => (k : ℝ) *
      (count (d, k) / (Zeta23.Ncount 0 ((10 : ℝ)^k) : ℝ) - 1 / 9))
      atTop (𝓝 (Hyman.centeredLogCoefficient d / Real.log 10)) := by
  intro _count d hd hd'
  change Tendsto (fun k : ℕ => (k : ℝ) *
    (inclusiveAnalyticZeroDigitCount d k / (Zeta23.Ncount 0 ((10 : ℝ)^k) : ℝ) - 1 / 9))
    atTop (𝓝 (Hyman.centeredLogCoefficient d / Real.log 10))
  obtain ⟨κ, _, hκ, he, hκ0, hs, h₀, hmom, hmass, _, _⟩ :=
    analytic_occurrence_window_of_integrated_explicit_formula
  simpa only [inclusiveZeroDigitCount, strictZeroDigitCount, inclusiveAnalyticZeroDigitCount,
    positiveAnalyticOrdinateMeasure_eq] using
      inclusive_zero_digit_limit (hκ.of_le (by norm_num)) he hs hκ0 h₀ hmom hmass hd hd'

end Hyman40234
