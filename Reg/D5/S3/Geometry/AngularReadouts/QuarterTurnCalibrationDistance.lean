import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Geometry.AngularReadouts.QuarterTurnCalibrationDistance
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Geometry.AngularReadouts.QuarterTurnCalibrationDistance
open _root_.D5.S3.Geometry.AngularReadouts.QuarterTurnCalibrationDistance
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

abbrev axialAmplitude := SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

def measured : Realization axialAmplitude := realize axialAmplitude (fun _ _ n => n) (fun e => nomatch e)

def erased : Realization axialAmplitude := realize axialAmplitude (fun _ _ _ => 0) (fun e => nomatch e)

private theorem depends : ObservationalDependence axialAmplitude measured := by
  intro _
  exact ⟨(), 0, 1, by change (0 : ℝ) ≠ 1; norm_num⟩

abbrev quarterArena : Arena where
  signature := axialAmplitude
  Law observer := ∀ (a b : ℝ) (_ha : 0 ≤ a) (_hb : 0 ≤ b) (_hba : b ≤ 2*a),
    (∀ x y : ℝ, x^2+y^2=1 →
      a*b-b^2/2 ≤ distance a b x y (-y) x ∧
      a*b-b^2/2 ≤ distance a b x y (-x) (-y) ∧
      a*b-b^2/2 ≤ distance a b x y y (-x)) ∧
    distance (observer.readout () () a) b (-1) 0 0 (-1) = a*b-b^2/2

private theorem erased_fails : ¬ quarterArena.Law erased := by
  intro law
  have boundary := (law 2 1 (by norm_num) (by norm_num) (by norm_num)).2
  change distance 0 1 (-1) 0 0 (-1) = (2:ℝ)*1-1^2/2 at boundary
  norm_num [distance,reading] at boundary

def registrationEvidence : Registration quarterArena (type_of% (@quarter_turn_minimum)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@quarter_turn_minimum,erased,erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity quarterArena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@quarter_turn_minimum) (Realization axialAmplitude) Unit Unit where
  unitName := `D5.S3.Geometry.AngularReadouts.QuarterTurnCalibrationDistance.quarter_turn_minimum.audit
  realizationName := `Reg.D5.S3.Geometry.AngularReadouts.QuarterTurnCalibrationDistance.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨quarterArena⟩
  objectArena := .source ⟨quarterArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source quarterArena ⟨registrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize axialAmplitude (fun _ _ e => e) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for the axial amplitude used to read the attaining pair.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.AngularReadouts.QuarterTurnCalibrationDistance
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "fn", "arg", "fn", "fn", "fn", "fn", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Geometry.AngularReadouts.QuarterTurnCalibrationDistance
