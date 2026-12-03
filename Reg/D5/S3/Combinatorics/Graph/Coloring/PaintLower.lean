import D5.S3.Combinatorics.Graph.Coloring.PaintLower
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.Coloring.PaintLower

open _root_.D5.S3.Combinatorics.Graph.Coloring.PaintGame
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ k => k + 3) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (m k : ℕ), R.readout () () k ≤ m → ¬ SikoraPaintable m k

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have win : SikoraPaintable 1 0 := by
    apply winning_of_card_le_tokens
    intro v _
    change (Finset.univ : Finset (Vertex (sikoraParts 1 0))).card ≤ 2
    decide
  exact h 1 0 (by decide) win

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro ⟨⟩
  exact ⟨(), 1, 2, by decide⟩

def sourceRegistration : Registration arena (type_of% @sikora_not_paintable) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sikora_not_paintable, rejected, rejected_law⟩
  sensitivity :=
    _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@sikora_not_paintable) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.Coloring.PaintGame.sikora_not_paintable.informationUnit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Coloring.PaintLower.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ k => k + 3) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Coloring.PaintLower
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "domain", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms audit

end Reg.D5.S3.Combinatorics.Graph.Coloring.PaintLower
