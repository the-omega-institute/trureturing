import D5.S3.Combinatorics.Graph.Coloring.PaintThreshold
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.Coloring.PaintThreshold

open _root_.D5.S3.Combinatorics.Graph.Coloring.PaintGame
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ m => 42 * m) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (m : ℕ), 0 < m →
    ∃ k : ℕ, IsSikoraThreshold m k ∧ m - 2 ≤ k ∧ k ≤ R.readout () () m

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨k, _, hlo, hhi⟩ := h 3 (by decide)
  change k ≤ 0 at hhi
  omega

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro ⟨⟩
  exact ⟨(), 1, 2, by decide⟩

def sourceRegistration : Registration arena (type_of% @sikora_question_9_5) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sikora_question_9_5, rejected, rejected_law⟩
  sensitivity :=
    _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@sikora_question_9_5) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.Coloring.PaintGame.sikora_question_9_5.informationUnit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Coloring.PaintThreshold.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ m => 42 * m) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Coloring.PaintThreshold
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "body", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms audit

end Reg.D5.S3.Combinatorics.Graph.Coloring.PaintThreshold
