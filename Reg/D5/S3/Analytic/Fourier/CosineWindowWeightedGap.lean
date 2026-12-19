import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Analytic.Fourier.CosineWindowWeightedGap
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Analytic.Fourier.CosineWindowWeightedGap

open _root_.D5.S3.Analytic.Fourier.CosineWindowWeightedGap
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit MeasureTheory Reg.Support
open scoped ENNReal NNReal

noncomputable section

abbrev signature := SingleDependentReadout.signature (Measure ℝ) (fun _ => ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ μ t => spectralCosine μ t) (fun e => nomatch e)

def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law model := ∀ (base ρ : Measure ℝ) [IsFiniteMeasure base] [IsProbabilityMeasure ρ]
    {w : ℝ≥0}, 0 < w → ∀ {R ε : ℝ}, 0 ≤ R → 0 < ε →
    ∃ (c : ContDiffBump (R+1)) (a : ℝ) (positive negative : Measure ℝ),
      c.rOut = 1/2 ∧ 0 < a ∧
      (∀ t, (model.readout ()) positive t - (model.readout ()) negative t = a*(c t + c (-t))) ∧
      positive Set.univ = (base + (w : ℝ≥0∞) • ρ) Set.univ ∧
      negative Set.univ = positive Set.univ ∧
      (∀ t, |(model.readout ()) positive t - (model.readout ()) (base + (w : ℝ≥0∞) • ρ) t| < ε ∧
        |(model.readout ()) negative t - (model.readout ()) (base + (w : ℝ≥0∞) • ρ) t| < ε) ∧
      (∀ t, |t| ≤ R → (model.readout ()) positive t = (model.readout ()) negative t) ∧
      (∃ u : ℝ≥0, u ≤ w ∧ ∃ addedPositive addedNegative : Measure ℝ,
        positive = base + (u : ℝ≥0∞) • ρ + addedPositive ∧
        negative = base + (u : ℝ≥0∞) • ρ + addedNegative ∧
        ∀ k : ℕ, Integrable (fun x => |x|^k) addedPositive ∧
          Integrable (fun x => |x|^k) addedNegative) ∧
      ∀ W : ℝ → ℝ, Continuous W → (∀ t ∈ Set.Ioo (R+1/2) (R+3/2), 0 < W t) →
        0 < ∫ t in Set.Ioi 0, W t * ((model.readout ()) positive t - (model.readout ()) negative t)

private theorem erased_rejected : ¬ arena.Law erased := by
  intro h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hh⟩ :=
    h (0 : Measure ℝ) (Measure.dirac 0) (w := 1) (by norm_num) (R := 0) (ε := 1)
      (by norm_num) (by norm_num)
  have hPos := hh (fun _ => 1) continuous_const (by simp)
  simp [erased, realize] at hPos

private theorem observed_dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨Measure.dirac 1, 0, Real.pi, ?_⟩
  change spectralCosine (Measure.dirac 1) 0 ≠ spectralCosine (Measure.dirac 1) Real.pi
  norm_num [spectralCosine, integral_dirac]

def sourceEvidence : Registration arena (type_of% (@cosine_window_near_weighted_gap)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@cosine_window_near_weighted_gap, erased, erased_rejected⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual erased erased_rejected
  dependence := observed_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@cosine_window_near_weighted_gap) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.Fourier.CosineWindowWeightedGap.cosine_window_near_weighted_gap.audit
  realizationName := `Reg.D5.S3.Analytic.Fourier.CosineWindowWeightedGap.sourceEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ μ t => spectralCosine μ t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := none
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Analytic.Fourier.CosineWindowWeightedGap
