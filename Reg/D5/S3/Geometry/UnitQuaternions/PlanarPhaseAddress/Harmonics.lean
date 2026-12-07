import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.Harmonics

namespace Reg.D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.Harmonics

noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open _root_.D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.FiniteReader
open _root_.D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.Observability
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support
open LeanInformationAudit

private abbrev signature :=
  SingleDependentReadout.signature Unit (fun _ => Phase) (fun _ => ℂ)

private def actual : Realization signature :=
  realize signature (fun _ _ phase => node phase) (fun e => nomatch e)

private def constantZero : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ p : Phase, r.readout () () p ≠ 0

private theorem rejects_zero : ¬ arena.Law constantZero := by
  intro h
  exact h 0 rfl

private theorem readings_differ : node 0 ≠ node 1 := by
  intro h
  have re := congrArg Complex.re h
  change ((phaseCoordinates 0).1 : ℝ) = ((phaseCoordinates 1).1 : ℝ) at re
  have coords : (phaseCoordinates 0).1 ≠ (phaseCoordinates 1).1 := by decide +kernel
  exact coords (by exact_mod_cast re)

def family : Registration arena (type_of% (@node_nonzero)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨node_nonzero, constantZero, rejects_zero⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual constantZero rejects_zero
  dependence := by
    rintro ⟨⟩
    exact ⟨(), 0, 1, readings_differ⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@node_nonzero) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.Observability.node_nonzero.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.Harmonics.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ phase => node phase) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.Harmonics
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.Harmonics
