import D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.CrossingPath
import Reg.Support.DependentFamily
import LeanInformationAuditInterface.Contract.Registration

/-! A dependent family witness for complementary crossing edge counts. -/

namespace Reg.D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.CrossingPath

open _root_.D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open Finset SimpleGraph

universe u

noncomputable section

abbrev signature : Signature where
  Params := Σ V : Type u, Σ _ : SimpleGraph V, Finset V
  State p := Finset p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

abbrev actual : Realization signature.{u} :=
  realize signature (fun _ p B => crossingEdges p.2.1 p.2.2 B) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u}
  Law r := ∀ {V : Type u} {G : SimpleGraph V} {A B : Finset V},
    Disjoint A B →
    r.readout () ⟨V, G, A⟩ B + crossingEdges Gᶜ B A = A.card * B.card

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  have he := h (G := (⊥ : SimpleGraph (ULift.{u} (Fin 2)))) (A := ∅) (B := ∅) (by simp)
  change 1 + crossingEdges _ ∅ ∅ = 0 at he
  simp [crossingEdges] at he

private theorem dependence : ObservationalDependence signature.{u} actual := by
  classical
  intro role
  let x : ULift.{u} (Fin 2) := ⟨0⟩
  let y : ULift.{u} (Fin 2) := ⟨1⟩
  have hxy : x ≠ y := by
    intro h
    exact (by decide : (0 : Fin 2) ≠ 1) (congrArg ULift.down h)
  refine ⟨⟨ULift.{u} (Fin 2), ⊤, {x}⟩, ∅, {y}, ?_⟩
  change crossingEdges (⊤ : SimpleGraph (ULift.{u} (Fin 2))) {x} ∅ ≠ crossingEdges ⊤ {x} {y}
  simp [crossingEdges, filter_singleton, top_adj, hxy]

def evidence : Registration arena.{u} (type_of% @crossingEdges_add_compl_eq.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨crossingEdges_add_compl_eq, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j h
      exact (h (Subsingleton.elim _ _)).elim
    · intro i
      exact nomatch i
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@crossingEdges_add_compl_eq.{u}) (Realization signature.{u}) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.crossingEdges_add_compl_eq.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.CrossingPath.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p B => crossingEdges p.2.1 p.2.2 B) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.CrossingPath
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.CrossingPath
