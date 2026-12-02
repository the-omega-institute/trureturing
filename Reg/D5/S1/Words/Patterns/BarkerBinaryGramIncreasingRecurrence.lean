import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S1.Words.Patterns.BarkerBinaryGramIncreasingRecurrence

/-! The observable for both laws is the literal matrix count as a function of width. -/

namespace Reg.D5.S1.Words.Patterns.BarkerBinaryGramIncreasingRecurrence

open _root_.D5.S1.Words.Patterns.BarkerBinaryGramIncreasingRecurrence
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => Nat) (fun _ => Nat)

private def actual : Realization signature :=
  realize signature (fun _ _ => a181270) (fun e => nomatch e)

private def constantOne : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨(), 0, 1, ?_⟩
  change a181270 0 ≠ a181270 1
  decide +kernel

private def recurrenceArena : Arena where
  signature := signature
  Law R :=
    ∀ n : Nat, 5 ≤ n →
      R.readout () () n + 16 * R.readout () () (n - 3) =
        4 * R.readout () () (n - 1) + 4 * R.readout () () (n - 2)

private theorem constantOne_fails_recurrence : ¬ recurrenceArena.Law constantOne := by
  intro h
  have bad := h 5 (by decide)
  exact (by decide : ¬ (17 : Nat) = 8) bad

def recurrenceFamily : Registration recurrenceArena (type_of% @result) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨result, constantOne, constantOne_fails_recurrence⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    recurrenceArena.Law actual constantOne constantOne_fails_recurrence
  dependence := actual_dependence

def recurrenceAudit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@result) (Realization signature) Unit Unit where
  unitName := `D5.S1.Words.Patterns.BarkerBinaryGramIncreasingRecurrence.result.__information_unit
  realizationName :=
    `Reg.D5.S1.Words.Patterns.BarkerBinaryGramIncreasingRecurrence.recurrenceFamily
  realizationSource := none
  generated := false
  arena := .source ⟨recurrenceArena⟩
  objectArena := .source ⟨recurrenceArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source recurrenceArena ⟨recurrenceFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ => a181270) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Words.Patterns.BarkerBinaryGramIncreasingRecurrence
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private def boundaryArena : Arena where
  signature := signature
  Law R :=
    let count := R.readout () ()
    count 4 + 16 * count 1 = 4 * count 3 + 4 * count 2 + 8

private theorem constantOne_fails_boundary : ¬ boundaryArena.Law constantOne := by
  exact (by decide : ¬ (17 : Nat) = 16)

def boundaryFamily : Registration boundaryArena (type_of% @width_four_residual) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨width_four_residual, constantOne, constantOne_fails_boundary⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    boundaryArena.Law actual constantOne constantOne_fails_boundary
  dependence := actual_dependence

def boundaryAudit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@width_four_residual) (Realization signature) Unit Unit where
  unitName :=
    `D5.S1.Words.Patterns.BarkerBinaryGramIncreasingRecurrence.width_four_residual.__information_unit
  realizationName :=
    `Reg.D5.S1.Words.Patterns.BarkerBinaryGramIncreasingRecurrence.boundaryFamily
  realizationSource := none
  generated := false
  arena := .source ⟨boundaryArena⟩
  objectArena := .source ⟨boundaryArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source boundaryArena ⟨boundaryFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ => a181270) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Words.Patterns.BarkerBinaryGramIncreasingRecurrence
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S1.Words.Patterns.BarkerBinaryGramIncreasingRecurrence
