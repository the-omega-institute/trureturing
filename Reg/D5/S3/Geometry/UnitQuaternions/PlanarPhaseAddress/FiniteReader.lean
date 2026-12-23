import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.FiniteReader

namespace Reg.D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.FiniteReader

set_option autoImplicit false
set_option relaxedAutoImplicit false

open _root_.D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.FiniteReader
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support
open LeanInformationAudit

private abbrev signature :=
  SingleDependentReadout.signature Unit (fun _ => Phase) (fun _ => ℚ × ℚ)

private def actual : Realization signature :=
  realize signature (fun _ _ phase => phaseCoordinates phase) (fun e => nomatch e)

private def constantZero : Realization signature :=
  realize signature (fun _ _ _ => (0, 0)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ p : Phase, r.readout () () p ∈ rationalUnitCircle

private theorem rejects_zero : ¬ arena.Law constantZero := by
  intro h
  have impossible : ((0, 0) : ℚ × ℚ) ∈ rationalUnitCircle := h 0
  norm_num [rationalUnitCircle] at impossible

private theorem readings_differ : phaseCoordinates 0 ≠ phaseCoordinates 1 := by
  intro h
  have eq := coordinates_distinct_and_unit.1 0 1 h
  exact (by decide : (0 : Phase) ≠ 1) eq

def family : Registration arena (type_of% (@coordinates_on_unit_circle)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨coordinates_on_unit_circle, constantZero, rejects_zero⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual constantZero rejects_zero
  dependence := by
    rintro ⟨⟩
    exact ⟨(), 0, 1, readings_differ⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@coordinates_on_unit_circle) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.FiniteReader.coordinates_on_unit_circle.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.FiniteReader.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ phase => phaseCoordinates phase) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.FiniteReader
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.FiniteReader
