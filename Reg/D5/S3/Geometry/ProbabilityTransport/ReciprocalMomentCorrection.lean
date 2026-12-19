import D5.S3.Geometry.ProbabilityTransport.ReciprocalMomentCorrection
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Reg.Support.SingleDependentReadout

/-! Observe the density cap of the reciprocal-moment and minimax witnesses. -/

namespace Reg.D5.S3.Geometry.ProbabilityTransport.ReciprocalMomentCorrection

open _root_.CostTransport.ReciprocalMomentCorrection
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit MeasureTheory Set
open scoped NNReal

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ≥0) (fun _ => ℝ≥0)

private def actual : Realization signature :=
  realize signature (fun _ _ cap => cap) (fun anchor => nomatch anchor)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun anchor => nomatch anchor)

private abbrev intervalArena : Arena where
  signature := signature
  Law O := ∀ (μ : Measure ℝ) [IsFiniteMeasure μ] (Δ : ℝ≥0) {b d pos neg : ℝ},
    0 < b → (∀ᵐ w ∂μ, b ≤ w) → 0 ≤ pos → 0 ≤ neg → ∀ (r : ℝ),
    (∃ h : ℝ → ℝ, Measurable h ∧ (∀ᵐ w ∂μ, |h w| ≤ (O.readout () () Δ : ℝ)) ∧
        (∫ w, h w ∂μ) = d ∧ (∫ w, max (h w) 0 ∂μ) ≤ pos ∧
        (∫ w, max (-h w) 0 ∂μ) ≤ neg ∧ (∫ w, w⁻¹ * h w ∂μ) = r) ↔
      (|d| ≤ (Δ : ℝ) * μ.real univ ∧ d ≤ pos ∧ -d ≤ neg) ∧
        r ∈ Icc (-momentEndpoint μ Δ (-d) neg pos) (momentEndpoint μ Δ d pos neg)

private abbrev minimaxArena : Arena where
  signature := signature
  Law O := ∀ (μ : Measure ℝ) [IsFiniteMeasure μ] (Δ : ℝ≥0) {a b d pos neg : ℝ},
    0 < a → a < b → (∀ᵐ w ∂μ, b ≤ w) → 0 ≤ pos → 0 ≤ neg →
    (|d| ≤ (Δ : ℝ) * μ.real univ ∧ d ≤ pos ∧ -d ≤ neg) →
    let lower := -momentEndpoint μ Δ (-d) neg pos
    let upper := momentEndpoint μ Δ d pos neg
    let r := min upper (max lower (2 * d / (a + b)))
    let err := max |d - a * r| |d - b * r|
    (∃ h : ℝ → ℝ, Measurable h ∧ (∀ᵐ w ∂μ, |h w| ≤ (O.readout () () Δ : ℝ)) ∧
      (∫ w, h w ∂μ) = d ∧ (∫ w, max (h w) 0 ∂μ) ≤ pos ∧
      (∫ w, max (-h w) 0 ∂μ) ≤ neg ∧ (∫ w, w⁻¹ * h w ∂μ) = r ∧
      (∀ t ∈ Icc a b, |correction μ h t| ≤ err) ∧
      ∃ t ∈ Icc a b, |correction μ h t| = err) ∧
    ∀ (h : ℝ → ℝ), Measurable h → (∀ᵐ w ∂μ, |h w| ≤ Δ) →
      (∫ w, h w ∂μ) = d → (∫ w, max (h w) 0 ∂μ) ≤ pos →
      (∫ w, max (-h w) 0 ∂μ) ≤ neg →
      ∃ t ∈ Icc a b, err + a * |(∫ w, w⁻¹ * h w ∂μ) - r| ≤ |correction μ h t|

private abbrev pointMeasure : Measure ℝ := Measure.dirac 1

private theorem pointSupport : ∀ᵐ w ∂pointMeasure, (1 : ℝ) ≤ w := by
  simp [pointMeasure, ae_dirac_eq]

private theorem zero_cap_conflicts (h : ℝ → ℝ)
    (hcap : ∀ᵐ w ∂pointMeasure, |h w| ≤ (0 : ℝ)) (hmean : (∫ w, h w ∂pointMeasure) = 1) :
    False := by
  have hcap' : |h 1| ≤ 0 := by simpa [pointMeasure, ae_dirac_eq] using hcap
  have hz := abs_eq_zero.mp (le_antisymm hcap' (abs_nonneg _))
  change (∫ w, h w ∂Measure.dirac (1 : ℝ)) = 1 at hmean
  rw [integral_dirac, hz] at hmean
  exact zero_ne_one hmean

private theorem interval_rejected : ¬ intervalArena.Law rejected := by
  intro law
  let r := ∫ w, w⁻¹ * (1 : ℝ) ∂pointMeasure
  have htarget := (reciprocal_moment_iff pointMeasure 1
    (b := 1) (d := 1) (pos := 1) (neg := 0) (by norm_num) pointSupport
    (by norm_num) (by norm_num) r).mp
      ⟨fun _ => 1, measurable_const, Filter.Eventually.of_forall (fun _ => by norm_num),
        by simp [pointMeasure], by norm_num [pointMeasure], by norm_num [pointMeasure], rfl⟩
  obtain ⟨h, _, hcap, hmean, _, _, _⟩ := (law pointMeasure 1
    (b := 1) (d := 1) (pos := 1) (neg := 0) (by norm_num) pointSupport
    (by norm_num) (by norm_num) r).mpr htarget
  exact zero_cap_conflicts h hcap hmean

private theorem minimax_rejected : ¬ minimaxArena.Law rejected := by
  intro law
  obtain ⟨⟨h, _, hcap, hmean, _, _, _, _, _⟩, _⟩ := law pointMeasure 1
    (a := 1/2) (b := 1) (d := 1) (pos := 1) (neg := 0)
    (by norm_num) (by norm_num) pointSupport (by norm_num) (by norm_num)
    (by simp [probReal_univ])
  exact zero_cap_conflicts h hcap hmean

def intervalSource : Registration intervalArena (type_of% @reciprocal_moment_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@reciprocal_moment_iff, rejected, interval_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    intervalArena.Law actual rejected interval_rejected
  dependence := by
    intro role
    exact ⟨(), 0, 1, zero_ne_one⟩

def intervalAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@reciprocal_moment_iff) (Realization signature) Unit Unit where
  unitName := `CostTransport.ReciprocalMomentCorrection.reciprocal_moment_iff.audit
  realizationName :=
    `Reg.D5.S3.Geometry.ProbabilityTransport.ReciprocalMomentCorrection.intervalSource
  realizationSource := none
  generated := false
  arena := .source ⟨intervalArena⟩
  objectArena := .source ⟨intervalArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source intervalArena ⟨intervalSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ cap => cap) (fun anchor => nomatch anchor))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.ReciprocalMomentCorrection
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "fn", "arg", "arg", "body", "arg", "fn", "arg", "fn",
        "arg", "body", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def minimaxSource : Registration minimaxArena (type_of% @exists_minimax_correction) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_minimax_correction, rejected, minimax_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    minimaxArena.Law actual rejected minimax_rejected
  dependence := by
    intro role
    exact ⟨(), 0, 1, zero_ne_one⟩

def minimaxAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_minimax_correction) (Realization signature) Unit Unit where
  unitName := `CostTransport.ReciprocalMomentCorrection.exists_minimax_correction.audit
  realizationName :=
    `Reg.D5.S3.Geometry.ProbabilityTransport.ReciprocalMomentCorrection.minimaxSource
  realizationSource := none
  generated := false
  arena := .source ⟨minimaxArena⟩
  objectArena := .source ⟨minimaxArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source minimaxArena ⟨minimaxSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ cap => cap) (fun anchor => nomatch anchor))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.ReciprocalMomentCorrection
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg",
        "arg", "body", "arg", "fn", "arg", "fn", "arg", "body", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.ProbabilityTransport.ReciprocalMomentCorrection
