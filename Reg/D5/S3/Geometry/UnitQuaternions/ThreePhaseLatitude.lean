import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Geometry.UnitQuaternions.ThreePhaseLatitude
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Geometry.UnitQuaternions.ThreePhaseLatitude
open _root_.D5.S3.Geometry.UnitQuaternions.ThreePhaseLatitude
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

abbrev scanSignature := SingleDependentReadout.signature Unit (fun _ => Observation) (fun _ => ℝ)
def measured : Realization scanSignature :=
  realize scanSignature (fun _ _ p => mean p) (fun e => nomatch e)
def erased : Realization scanSignature :=
  realize scanSignature (fun _ _ _ => 0) (fun e => nomatch e)

private def axialOnly : Form := ⟨1,0,0,0,0,0⟩
private def tangentOnly : Form := ⟨0,1,0,0,0,0⟩
private def axisTest : Observation := ⟨axialOnly,5,0⟩
private def tangentTest : Observation := ⟨tangentOnly,5,0⟩

private theorem depends : ObservationalDependence scanSignature measured := by
  intro _
  refine ⟨(),axisTest,tangentTest,?_⟩
  change mean axisTest ≠ mean tangentTest
  rw [(three_phase_latitude_mean axisTest).1,(three_phase_latitude_mean tangentTest).1]
  norm_num [axisTest,tangentTest,axialOnly,tangentOnly,Form.trace]

abbrev scanArena : Arena where
  signature := scanSignature
  Law observer := ∀ (o : Observation),
    observer.readout () () o =
      (o.form.trace + (2*o.curvature^2-1)*o.form.axial)/(2*(1+o.curvature^2)) ∧
    ∀ (p : Form) (t : ℝ), p.trace = o.form.trace →
      (mean o = mean ⟨p,o.curvature,t⟩ ↔ 2*o.curvature^2=1 ∨ o.form.axial=p.axial)

private theorem erased_fails : ¬scanArena.Law erased := by
  intro law
  have per := (law axisTest).1
  change (0:ℝ) = _ at per
  norm_num [axisTest,axialOnly,Form.trace] at per

def registrationEvidence : Registration scanArena (type_of% (@three_phase_latitude_mean)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@three_phase_latitude_mean, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity scanArena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@three_phase_latitude_mean) (Realization scanSignature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.ThreePhaseLatitude.three_phase_latitude_mean.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.ThreePhaseLatitude.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨scanArena⟩
  objectArena := .source ⟨scanArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source scanArena ⟨registrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scanSignature (fun _ _ p => mean p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for the average of the three angular samples.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.ThreePhaseLatitude
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","fn","arg","fn","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Geometry.UnitQuaternions.ThreePhaseLatitude
