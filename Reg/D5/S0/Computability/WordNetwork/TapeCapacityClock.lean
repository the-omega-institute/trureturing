import D5.S0.Computability.WordNetwork.TapeCapacityClock
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false

namespace Reg.D5.S0.Computability.WordNetwork.TapeCapacityClock

open _root_.D5.S0.Computability.WordNetwork
open _root_.D5.S0.Computability.WordNetwork.TapeCapacityClock
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

private abbrev Params := Σ states : Nat, Σ _ : Program states, Config

private abbrev port : Signature :=
  signature Params (fun _ => Nat) (fun _ => CheckResult)

private def actual : Realization port :=
  realize port (fun _ param limit => assess param.2.1 limit param.2.2) (fun e => nomatch e)

private def exhausted : Realization port :=
  realize port (fun _ _ _ => .observed none) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := port
  Law O := ∀ {states : Nat} (p : Program states) (start : Config) (limit : Nat),
    start.Valid states → IsCorrect p start limit (O.readout () ⟨states, p, start⟩ limit)

private def halter : Program 1 :=
  ⟨by decide, 0, Vector.replicate 1 (Vector.replicate 4 (.halt false))⟩

private def start : Config := ⟨0, ⟨[], [0]⟩⟩

private theorem exhausted_fails : ¬ arena.Law exhausted := by
  intro law
  have valid : start.Valid 1 := by
    simp [start, Config.Valid, Tape.Valid]
  have verdict := law halter start 1 valid
  change IsCorrect halter start 1 (.observed none) at verdict
  have early := (verdict 1).1
  change some (Sum.inr (α := Fault) (false, start.tape)) = none at early
  cases early

private theorem depends : ObservationalDependence port actual := by
  intro role
  cases role
  refine ⟨⟨1, halter, start⟩, 0, 1, ?_⟩
  intro same
  change CheckResult.over 0 1 = .observed (some (.inr (false, start.tape))) at same
  cases same

private theorem source_law : (type_of% @assessment_spec) ↔ arena.Law actual := by
  rfl

def family : Registration arena (type_of% @assessment_spec) where
  actual := actual
  bridge := source_law
  variation := ⟨source_law.mp @assessment_spec, exhausted, exhausted_fails⟩
  sensitivity := sensitivity arena.Law actual exhausted exhausted_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@assessment_spec) (Realization port) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.TapeCapacityClock.assessment_spec.audit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.TapeCapacityClock.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize port (fun _ param limit => assess param.2.1 limit param.2.2)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.TapeCapacityClock
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S0.Computability.WordNetwork.TapeCapacityClock
