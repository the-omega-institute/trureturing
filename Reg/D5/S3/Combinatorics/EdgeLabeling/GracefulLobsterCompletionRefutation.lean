import D5.S3.Combinatorics.EdgeLabeling.GracefulLobsterCompletionRefutation
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Leastness as a readout on sets of admissible completion spans. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.EdgeLabeling.GracefulLobsterCompletionRefutation

open _root_.D5.S3.Combinatorics.EdgeLabeling.GracefulLobsterCompletionRefutation
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => Set ℕ) (fun _ => ℕ → Prop)

private def actual : Realization signature :=
  realize signature (fun _ _ spans => IsLeast spans) (fun e => nomatch e)

private def emptySpans : Realization signature :=
  realize signature (fun _ _ _ => IsLeast (∅ : Set ℕ)) (fun e => nomatch e)

private def arena : Arena where
  signature := signature
  Law R := R.readout () () Completion.{0} 8

private theorem emptySpans_rejected : ¬ arena.Law emptySpans := fun h => h.1

def spanFamily : Registration arena (type_of% @minimum_span) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨minimum_span, emptySpans, emptySpans_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual emptySpans emptySpans_rejected
  dependence := by
    intro _
    refine ⟨(), Completion.{0}, (∅ : Set ℕ), ?_⟩
    intro h
    exact emptySpans_rejected ((congrFun h 8).mp minimum_span)

def spanAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@minimum_span) (Realization signature) Unit Unit where
  unitName := Lean.Name.str ``minimum_span "__information_unit"
  realizationName := ``spanFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨spanFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ spans => IsLeast spans) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.EdgeLabeling.GracefulLobsterCompletionRefutation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.EdgeLabeling.GracefulLobsterCompletionRefutation
