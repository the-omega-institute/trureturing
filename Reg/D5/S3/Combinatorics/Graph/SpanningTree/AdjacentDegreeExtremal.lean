import Reg.D5.S3.Combinatorics.Graph.SpanningTree.HaProblem41

/-! Cardinality readout for the independent witness. -/

namespace Reg.D5.S3.Combinatorics.Graph.SpanningTree.AdjacentDegreeExtremal

open _root_.D5.S3.Combinatorics.Graph.SpanningTree.AdjacentDegreeExtension
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Reg.D5.S3.Combinatorics.Graph.SpanningTree.HaProblem41
  (cardSignature actual bad star_obstruction card_dependence rejected_sensitivity)
open SimpleGraph Finset LeanInformationAudit
set_option autoImplicit false
set_option relaxedAutoImplicit false

universe u
noncomputable section

local instance {V : Type u} (G : SimpleGraph V) : DecidableRel G.Adj := Classical.decRel _

abbrev arena : Arena where
  signature := cardSignature.{u}
  Law O := ∀ {V : Type u} [Fintype V] {G : SimpleGraph V} {k : ℕ},
    2 ≤ k → G.Connected →
    (¬ ∃ T ≤ G, T.IsTree ∧ AdjacentDegreeBound k T) →
    ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧ O.readout () V I = k + 1 ∧
      (∑ v ∈ I, G.degree v) ≤ (Fintype.card V - 2) + (Fintype.card V - 2) / k

private theorem bad_law : ¬ arena.{u}.Law bad := by
  intro h
  obtain ⟨I, _, hc, _⟩ := h (k := 2) (by decide) (connected_starGraph _) star_obstruction
  change 0 = 2 + 1 at hc
  exact (by decide : ¬ ((0 : ℕ) = 2 + 1)) hc

def family : Registration arena.{u} (type_of% @exists_independent_degree_sum_le_of_no_bounded_spanning_tree.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨exists_independent_degree_sum_le_of_no_bounded_spanning_tree, bad, bad_law⟩
  sensitivity := rejected_sensitivity _ _ _ bad_law
  dependence := card_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_independent_degree_sum_le_of_no_bounded_spanning_tree.{u}) (Realization cardSignature.{u}) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.SpanningTree.AdjacentDegreeExtension.exists_independent_degree_sum_le_of_no_bounded_spanning_tree.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.SpanningTree.AdjacentDegreeExtremal.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize cardSignature.{u}
    (fun _ _ I => I.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.SpanningTree.AdjacentDegreeExtremal
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Graph.SpanningTree.AdjacentDegreeExtremal
