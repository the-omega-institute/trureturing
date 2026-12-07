import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Geometry.UnitQuaternions.TerminalTangentBearing

namespace Reg.D5.S3.Geometry.UnitQuaternions.TerminalTangentBearing

open scoped Quaternion
open _root_.D5.S3.Geometry.UnitQuaternions.TerminalTangentBearing
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev Q := ℍ[ℚ]
private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => Q) (fun _ => Q → Q → ℚ)

private def actual : Realization signature :=
  realize signature (fun _ _ => comparison) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := BearingLaw (R.readout () ())

private def midpoint : Q := ⟨-1/2, 1/2, -1/2, 1/2⟩
private def endpoint : Q := ⟨0, 0, 1, 0⟩

local macro "check_coordinates" : tactic =>
  `(tactic| norm_num [comparison, transport, dot, midpoint, endpoint,
    Quaternion.normSq_def', Quaternion.re_mul])

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have hh := (h 1 midpoint endpoint
    (by check_coordinates) (by check_coordinates) (by check_coordinates) (by check_coordinates) (by check_coordinates) (by check_coordinates)).2.2.1
  change ((1 + dot 1 midpoint)*(1 + dot midpoint endpoint))*(1 + 0) =
    (1 + dot 1 midpoint + dot midpoint endpoint)^2 at hh
  exact (by check_coordinates : ¬ ((1 + dot 1 midpoint)*(1 + dot midpoint endpoint))*(1 + 0) =
    (1 + dot 1 midpoint + dot midpoint endpoint)^2) hh

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 1, -1, ?_⟩
  intro h
  have heq := congrFun (congrFun h midpoint) endpoint
  change comparison 1 midpoint endpoint = comparison (-1) midpoint endpoint at heq
  exact (by check_coordinates : comparison 1 midpoint endpoint ≠ comparison (-1) midpoint endpoint) heq

def family : Registration arena (type_of% @terminal_tangent_bearing) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨terminal_tangent_bearing, erased, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@terminal_tangent_bearing) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.TerminalTangentBearing.terminal_tangent_bearing.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.TerminalTangentBearing.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ => comparison) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.TerminalTangentBearing
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Geometry.UnitQuaternions.TerminalTangentBearing
