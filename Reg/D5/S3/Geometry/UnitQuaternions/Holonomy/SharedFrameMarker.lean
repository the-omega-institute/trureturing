import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Geometry.UnitQuaternions.Holonomy.SharedFrameMarker

namespace Reg.D5.S3.Geometry.UnitQuaternions.Holonomy.SharedFrameMarker

set_option autoImplicit false
set_option relaxedAutoImplicit false

open _root_.D5.S3.Geometry.UnitQuaternions.Holonomy.OctantTraceFrame (Axis)
open _root_.D5.S3.Geometry.UnitQuaternions.Holonomy.SharedFrameMarker
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support
open LeanInformationAudit

private abbrev signature :=
  SingleDependentReadout.signature (Σ _ : Axis, Draw) (fun _ => Bool) (fun _ => ℤ)

private def actual : Realization signature :=
  realize signature (fun _ p negative => score (record p.1 negative p.2 p.2)) (fun e => nomatch e)

private def constantZero : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ (normal : Axis) (u : Draw) (negative : Bool),
    r.readout () ⟨normal, u⟩ negative = if negative then -1 else 1

private theorem rejects_zero : ¬ arena.Law constantZero := by
  intro h
  have impossible : (0 : ℤ) = 1 := h 0 0 false
  norm_num at impossible

private theorem signs_differ :
    score (record 0 false 0 0) ≠ score (record 0 true 0 0) := by
  rw [shared_score, shared_score]
  norm_num

def family : Registration arena (type_of% (@shared_score)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨shared_score, constantZero, rejects_zero⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual constantZero rejects_zero
  dependence := by
    rintro ⟨⟩
    exact ⟨⟨0, 0⟩, false, true, signs_differ⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@shared_score) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.Holonomy.SharedFrameMarker.shared_score.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.Holonomy.SharedFrameMarker.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p negative => score (record p.1 negative p.2 p.2)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.Holonomy.SharedFrameMarker
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Geometry.UnitQuaternions.Holonomy.SharedFrameMarker
