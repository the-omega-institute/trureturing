import D5.S3.Combinatorics.Graph.MutualVisibility.IntermediateDualReduction.ExactThree
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Encoded source words in the dual graph reduction. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.MutualVisibility.IntermediateDualReduction.ExactThree

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.Graph.MutualVisibility.IntermediateDualReduction
open _root_.D5.S3.Combinatorics.Graph.MutualVisibility.IntermediateDualReduction.ExactThree
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

abbrev wordSignature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => CNF) (fun _ => List Bool)

def wordActual : Realization wordSignature :=
  realize wordSignature (fun _ _ f => encode f) (fun i => nomatch i)

private def wordRejected : Realization wordSignature :=
  realize wordSignature (fun _ _ _ => []) (fun i => nomatch i)

abbrev wordArena : Arena where
  signature := wordSignature
  Law R := ∀ w, Language w ↔ ∃ f : CNF, R.readout () () f = w ∧
    ∃ hf : WellFormed f, ∃ X : Finset (Vertex (formula hf)),
      DualShortest (G (formula hf)) X (k (formula hf))

private theorem wordRejected_law : ¬ wordArena.Law wordRejected := by
  intro h
  have hsat : Language (encode []) :=
    ⟨[], rfl, by simp [WellFormed], fun _ => false, by simp⟩
  obtain ⟨_, hword, _⟩ := (h (encode [])).mp hsat
  exact (by decide : ([] : List Bool) ≠ encode []) hword

private theorem word_depends : ObservationalDependence wordSignature wordActual := by
  intro role
  cases role
  exact ⟨(), [], [[(0, false), (1, false), (2, false)]], by decide⟩

def wordSource : Registration wordArena (type_of% (@encoded_exact_three_iff_dual)) where
  actual := wordActual
  bridge := Iff.rfl
  variation := ⟨encoded_exact_three_iff_dual, wordRejected, wordRejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity wordArena.Law wordActual
    wordRejected wordRejected_law
  dependence := word_depends

def wordRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@encoded_exact_three_iff_dual) (Realization wordSignature) Unit Unit where
  unitName := Lean.Name.str ``encoded_exact_three_iff_dual "__information_unit"
  realizationName := ``wordSource
  realizationSource := none
  generated := false
  arena := .source ⟨wordArena⟩
  objectArena := .source ⟨wordArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source wordArena ⟨wordSource⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize wordSignature (fun _ _ f => encode f) (fun i => nomatch i))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.MutualVisibility.IntermediateDualReduction.ExactThree
    definition := none
    coordinates := #[]
    readouts := #[{
      -- Select the source encoding in the graph side of the word equivalence.
      path := #["body", "arg", "arg", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.MutualVisibility.IntermediateDualReduction.ExactThree
