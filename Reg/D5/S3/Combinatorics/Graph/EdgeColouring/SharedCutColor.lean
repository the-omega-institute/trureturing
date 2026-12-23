import D5.S3.Combinatorics.Graph.EdgeColouring.SharedCutColor
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Read the row of the vertex in the exact shared-matching incidence law. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.EdgeColouring.SharedCutColor

open SimpleGraph
open _root_.OddDirectProductFactors
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

private abbrev matchingSignature : Signature :=
  signature (Σ _ : ℕ, ℕ) (fun p => Vertex p.1 p.2) (fun p => Walecki.Row p.1)

private def actual : Realization matchingSignature :=
  realize matchingSignature (fun _ _ x => x.1) (fun e => nomatch e)

private def intervention : Realization matchingSignature :=
  realize matchingSignature (fun _ _ _ => none) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := matchingSignature
  Law R := ∀ {r n : ℕ} [NeZero r] [Fact (1 < n)] (hn : 5 ≤ n) (ho : Odd n) (x : Vertex r n),
    ((∃! y, s(x,y) ∈ (sharedCuts hn ho).edgeSet) ↔ R.readout () ⟨r, n⟩ x ≠ none) ∧
      ((¬ ∃ y, s(x,y) ∈ (sharedCuts hn ho).edgeSet) ↔ x.1 = none)

private theorem intervention_fails : ¬ arena.Law intervention := by
  intro h
  haveI : Fact (1 < (5 : ℕ)) := ⟨by decide⟩
  let x : Vertex 1 5 := (some 0, 0)
  have hp := (sharedCuts_coverage (by decide : 5 ≤ 5) (by decide : Odd 5) x).1.mpr
    (show x.1 ≠ none from Option.some_ne_none _)
  exact (@h 1 5 inferInstance inferInstance (by decide) (by decide) x).1.mp hp rfl

private def family : Registration arena (type_of% @sharedCuts_coverage) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sharedCuts_coverage, intervention, intervention_fails⟩
  sensitivity := sensitivity arena.Law actual intervention intervention_fails
  dependence := by
    intro i
    exact ⟨⟨1, 5⟩, (some 0, 0), (none, 0), Option.some_ne_none _⟩

def sharedIncidenceBinding : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sharedCuts_coverage) (Realization matchingSignature) Unit Unit where
  unitName := `OddDirectProductFactors.sharedCuts_coverage.__information_unit
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize matchingSignature (fun _ _ x => x.1) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.EdgeColouring.SharedCutColor
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.EdgeColouring.SharedCutColor
