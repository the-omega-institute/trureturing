/- GID: D5/S3/Weil/Mertens/IntegratedExplicit/ZeroDigits/AnalyticOccurrenceParameters
   generality: I
   mirror-B: D5/B/S3/Weil/Mertens/IntegratedExplicit/ZeroDigits/AnalyticOccurrenceParameters
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Identify counting measures on the analytic-order occurrence fibers. -/
import D5.S3.Weil.Mertens.IntegratedExplicit.ZeroDigits.WindowSmoothing

open MeasureTheory Set
open scoped ENNReal
open D5.S3.Weil.ZeroData.ActualReciprocalSquareBounds
open D5.S3.Weil.ZetaBridge.ClassicExplicitFormula (zeroEquiv multiplicity_eq_zeroMult)

set_option autoImplicit false

noncomputable section

namespace Hyman40234

/-- One occurrence for each copy in the analytic order of each distinct zero. -/
abbrev AnalyticZeroOccurrence :=
  Σ ρ : {ρ : ℂ // Zeta23.IsNontrivialZero ρ}, Fin (Zeta23.zeroMult ρ.1)

abbrev PositiveAnalyticZeroOccurrence :=
  {p : AnalyticZeroOccurrence // 0 < p.1.1.im}

def analyticOccurrenceEquiv : ℕ ≃ AnalyticZeroOccurrence :=
  actualOccurrenceEquiv.trans ((zeroEquiv actualData).sigmaCongr
    (fun n => finCongr (multiplicity_eq_zeroMult actualData n)))

theorem analyticOccurrenceEquiv_ordinate (n : ℕ) :
    (analyticOccurrenceEquiv n).1.1.im = ordinate n := rfl

local instance : MeasurableSpace AnalyticZeroOccurrence := ⊤

/-- Counting the analytic-order fibers before taking the ordinate. -/
def analyticOrdinateMeasure : Measure ℝ :=
  Measure.map (fun p : AnalyticZeroOccurrence => p.1.1.im) Measure.count

/-- Counting the strictly positive analytic-order fibers before taking the ordinate. -/
def positiveAnalyticOrdinateMeasure : Measure ℝ :=
  Measure.map (fun p : PositiveAnalyticZeroOccurrence => p.1.1.1.im) Measure.count

theorem analyticOrdinateMeasure_eq : analyticOrdinateMeasure = ordinateMeasure := by
  have hm : Measurable (fun p : AnalyticZeroOccurrence => p.1.1.im) :=
    measurable_from_top
  have ho : Measurable ordinate := measurable_of_countable ordinate
  ext s hs
  rw [analyticOrdinateMeasure, ordinateMeasure, Measure.map_apply hm hs, Measure.map_apply ho hs,
    Measure.count_apply (hm hs), Measure.count_apply (ho hs)]
  have e : (ordinate ⁻¹' s : Set ℕ) ≃
      ((fun p : AnalyticZeroOccurrence => p.1.1.im) ⁻¹' s : Set AnalyticZeroOccurrence) :=
    analyticOccurrenceEquiv.subtypeEquiv fun n => by
      change ordinate n ∈ s ↔ (analyticOccurrenceEquiv n).1.1.im ∈ s
      rw [analyticOccurrenceEquiv_ordinate]
  exact congrArg ((↑) : ℕ∞ → ℝ≥0∞) (Set.encard_congr e).symm

theorem positiveAnalyticOrdinateMeasure_eq :
    positiveAnalyticOrdinateMeasure = positiveOrdinateMeasure := by
  have hm : Measurable (fun p : AnalyticZeroOccurrence => p.1.1.im) :=
    measurable_from_top
  have hp : Measurable (fun p : PositiveAnalyticZeroOccurrence => p.1.1.1.im) :=
    hm.comp measurable_subtype_coe
  ext s hs
  rw [positiveAnalyticOrdinateMeasure, positiveOrdinateMeasure, ← analyticOrdinateMeasure_eq,
    Measure.restrict_apply hs, Measure.map_apply hp hs, analyticOrdinateMeasure,
    Measure.map_apply hm (hs.inter measurableSet_Ioi), Measure.count_apply (hp hs),
    Measure.count_apply (hm (hs.inter measurableSet_Ioi))]
  have e : ((fun p : PositiveAnalyticZeroOccurrence => p.1.1.1.im) ⁻¹' s :
      Set PositiveAnalyticZeroOccurrence) ≃
      ((fun p : AnalyticZeroOccurrence => p.1.1.im) ⁻¹' (s ∩ Ioi 0) :
        Set AnalyticZeroOccurrence) :=
    (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun p : AnalyticZeroOccurrence => 0 < p.1.1.im) (fun p => p.1.1.im ∈ s)).trans
      (Equiv.subtypeEquivRight fun _ => and_comm)
  exact congrArg ((↑) : ℕ∞ → ℝ≥0∞) (Set.encard_congr e)

end Hyman40234
