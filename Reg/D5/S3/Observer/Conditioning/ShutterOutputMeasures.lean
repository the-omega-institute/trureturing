import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Observer.Conditioning.ShutterOutputMeasures
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Observer.Conditioning.ShutterOutputMeasures
open Set MeasureTheory
open scoped NNReal ENNReal
open _root_.D5.S3.Observer.Conditioning.TriangleShutterRigidity
open _root_.D5.S3.Observer.Conditioning.ShutterOutputMeasures
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

abbrev observation := SingleDependentReadout.signature Unit (fun _ => Phase → ℝ) (fun _ => Measure ℝ)

def measured : Realization observation :=
  realize observation (fun _ _ g => output g) (fun e => nomatch e)

def erased : Realization observation :=
  realize observation (fun _ _ _ => 0) (fun e => nomatch e)

private theorem depends : ObservationalDependence observation measured := by
  intro _
  refine ⟨(),fun _ => 0,fun _ => 1,?_⟩
  change output (fun _ => 0) ≠ output (fun _ => 1)
  intro h
  have test := congrArg (fun μ : Measure ℝ => μ {0}) h
  simp [output, Measure.map_const, AddCircle.measure_univ, Measure.dirac_apply'] at test

abbrev distributionArena : Arena where
  signature := observation
  Law observer := ∀ (L : ℝ≥0) (_ : (2 : ℝ) ≤ L) (μ : Measure ℝ) [IsProbabilityMeasure μ],
    μ (Icc (0 : ℝ) 1)ᶜ = 0 → distributionLaw L μ (observer.readout () ())

private theorem erased_fails : ¬distributionArena.Law erased := by
  intro law
  let U : Measure ℝ := (volume : Measure ℝ).restrict (Icc 0 1)
  have mass : U univ = 1 := by simp [U, Real.volume_Icc]
  let _ : IsProbabilityMeasure U := ⟨mass⟩
  have carried : U (Icc (0 : ℝ) 1)ᶜ = 0 := by simp [U]
  have haveLaw := law 2 (by norm_num) U carried
  obtain ⟨_,_,_,impossible⟩ := haveLaw.mpr (by
    intro E hE inside
    simp [U,Measure.restrict_apply hE,inter_eq_left.mpr inside])
  change (0 : Measure ℝ) = U at impossible
  rw [←impossible] at mass
  simp at mass

def registrationEvidence : Registration distributionArena (type_of% (@shutter_output_measures)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@shutter_output_measures, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity distributionArena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@shutter_output_measures) (Realization observation) Unit Unit where
  unitName := `D5.S3.Observer.Conditioning.ShutterOutputMeasures.shutter_output_measures.audit
  realizationName := `Reg.D5.S3.Observer.Conditioning.ShutterOutputMeasures.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨distributionArena⟩
  objectArena := .source ⟨distributionArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source distributionArena ⟨registrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize observation (fun _ _ g => output g) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The selected operand is the measured output distribution as a function of the shutter.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Conditioning.ShutterOutputMeasures
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","body","body","arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Observer.Conditioning.ShutterOutputMeasures
