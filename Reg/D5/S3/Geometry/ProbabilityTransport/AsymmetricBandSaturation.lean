import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Geometry.ProbabilityTransport.AsymmetricBandSaturation
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Reg.Support.DependentFamily
import Reg.Support.SingleDependentReadout

/-! The upper law uses the upper weight increment in its residual transfer. -/

namespace Reg.D5.S3.Geometry.ProbabilityTransport.AsymmetricBandSaturation

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit MeasureTheory Set
open scoped ENNReal NNReal

universe u

noncomputable section

@[reducible] def signature : Signature where
  Params := Unit
  State _ := ℝ≥0
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ≥0
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ b => b) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

@[reducible] def arena : Arena where
  signature := signature
  Law O := ∀ {X : Type u} [MeasurableSpace X]
    (P remainder low high : Measure X) [IsProbabilityMeasure P]
    [IsFiniteMeasure remainder] [IsFiniteMeasure low] [IsFiniteMeasure high]
    (_ : remainder + low + high = P)
    (a b k : ℝ≥0) (_ : a ≤ 1)
    (_ : k * b ≤ a) (_ : k * a ≤ b)
    (_ : (k : ℝ) * low.real univ = high.real univ),
    ∃ common : Measure X, IsFiniteMeasure common ∧
      common = remainder + (1 - k * b) • low + (1 - a) • high ∧
      let down := common + (k * (a + b)) • low
      let up := common + (a + O.readout () () b) • high
      IsProbabilityMeasure down ∧ IsProbabilityMeasure up ∧
      (1 - a) • P ≤ down ∧ down ≤ (1 + b) • P ∧
      (1 - a) • P ≤ up ∧ up ≤ (1 + b) • P

private theorem rejected_law : ¬ (arena.{u}).Law rejected := by
  intro hlaw
  letI : MeasurableSpace (ULift.{u} Unit) := ⊤
  let part : Measure (ULift.{u} Unit) := (1 / 2 : ℝ≥0) • Measure.dirac (ULift.up ())
  let P := 0 + part + part
  have hpart : part.real univ = (1 / 2 : ℝ) := by
    simp [part]
  let : IsProbabilityMeasure P := isProbabilityMeasure_iff_real.2 (by
    dsimp only [P]
    rw [zero_add, measureReal_add_apply (by finiteness) (by finiteness), hpart]
    norm_num)
  obtain ⟨common, _, hcommon, _, hup, _⟩ :=
    @hlaw (ULift.{u} Unit) _ P 0 part part _ _ _ _ (show 0 + part + part = P from rfl)
      1 1 1 le_rfl (by norm_num) (by norm_num) (by simp)
  have hc : common = 0 := by simpa using hcommon
  have h := isProbabilityMeasure_iff_real.1 hup
  change (common + (1 + rejected.readout () () 1) • part).real univ = 1 at h
  have hr : rejected.readout () () 1 = 0 := rfl
  rw [hc, hr, add_zero, one_smul, zero_add, hpart] at h
  norm_num at h

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  exact ⟨(), 0, 1, zero_ne_one⟩

def sourceRegistration :
    Registration arena.{u} (type_of% (@_root_.CostTransport.asymmetric_band_saturation.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.CostTransport.asymmetric_band_saturation.{u}, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity (arena.{u}).Law actual
    rejected rejected_law
  dependence := dependence

def registration_1 :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@_root_.CostTransport.asymmetric_band_saturation.{u}) (Realization signature) Unit Unit where
  unitName := `CostTransport.asymmetric_band_saturation.audit
  realizationName :=
    `Reg.D5.S3.Geometry.ProbabilityTransport.AsymmetricBandSaturation.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨sourceRegistration.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ b => b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.AsymmetricBandSaturation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "arg", "body", "value", "arg", "fn", "arg", "arg"]
      stateBinder := 12
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.ProbabilityTransport.AsymmetricBandSaturation
