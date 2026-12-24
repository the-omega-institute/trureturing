import D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.CrossingFive
import Reg.Support.DependentFamily
import LeanInformationAuditInterface.Contract.Registration

/-! Dependent family witnesses for the finite graph bounds. -/

namespace Reg.D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.CrossingFive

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
  realize signature (fun _ _ _ => 10) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u}
  Law r := ∀ {V : Type u} {G : SimpleGraph V} {A B : Finset V},
    1 ≤ A.card → 2 ≤ B.card → ¬ CrossingFive G A B →
    r.readout () ⟨V, G, A⟩ B + 2 ≤ 2 * A.card + B.card

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  classical
  intro h
  let v : ULift.{u} (Fin 2) := ⟨0⟩
  let A : Finset (ULift.{u} (Fin 2)) := {v}
  let B : Finset (ULift.{u} (Fin 2)) := univ
  have ha : A.card = 1 := by simp [A]
  have hb : B.card = 2 := by simp [B]
  have hpath : ¬ CrossingFive (⊥ : SimpleGraph (ULift.{u} (Fin 2))) A B := by
    rintro ⟨a, b, _, _, he⟩
    exact (he 0).1
  have he := h (by omega : 1 ≤ A.card) (by omega : 2 ≤ B.card) hpath
  change 10 + 2 ≤ 2 * A.card + B.card at he
  omega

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

def evidence : Registration arena.{u} (type_of% @crossingEdges_add_two_le_of_no_crossingFive.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨crossingEdges_add_two_le_of_no_crossingFive, rejected, rejected_law⟩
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
    (@crossingEdges_add_two_le_of_no_crossingFive.{u}) (Realization signature.{u}) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.crossingEdges_add_two_le_of_no_crossingFive.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.CrossingFive.evidence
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
    owner := `D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.CrossingFive
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.CrossingFive
