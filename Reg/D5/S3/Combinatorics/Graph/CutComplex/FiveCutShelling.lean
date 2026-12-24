import D5.S3.Combinatorics.Graph.CutComplex.FiveCutShelling
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Data.Fintype.Powerset
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.CutComplex.FiveCutShelling

open LeanInformationAudit
open _root_.HexFour (DisconnectedSet HasCutShelling NoFourCycle)
open _root_.HexFive (HasFiveCycleAt hasCutShelling_five_of_maxDegree_le_three)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

universe u
private abbrev TestVertex := ULift.{u} (Fin 7)
private def leftFacet : Finset TestVertex := {⟨0⟩, ⟨1⟩}
private def rightFacet : Finset TestVertex := {⟨2⟩, ⟨3⟩}

private def adjacency (a b : TestVertex) : Prop :=
  a ≠ b ∧
    ((a.down < 5 ∧ b.down < 5) ∨
      (a.down = 5 ∧ b ∈ leftFacet) ∨ (b.down = 5 ∧ a ∈ leftFacet) ∨
      (a.down = 6 ∧ b ∈ rightFacet) ∨ (b.down = 6 ∧ a ∈ rightFacet))

private def obstruction : SimpleGraph TestVertex where
  Adj := adjacency
  symm := ⟨by
    intro a b h
    rcases h with ⟨hne, h | h | h | h | h⟩
    · exact ⟨hne.symm, Or.inl ⟨h.2, h.1⟩⟩
    · exact ⟨hne.symm, Or.inr (Or.inr (Or.inl h))⟩
    · exact ⟨hne.symm, Or.inr (Or.inl h)⟩
    · exact ⟨hne.symm, Or.inr (Or.inr (Or.inr (Or.inr h)))⟩
    · exact ⟨hne.symm, Or.inr (Or.inr (Or.inr (Or.inl h)))⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private instance : DecidableRel obstruction.Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧
    ((a.down < 5 ∧ b.down < 5) ∨
      (a.down = 5 ∧ b ∈ leftFacet) ∨ (b.down = 5 ∧ a ∈ leftFacet) ∨
      (a.down = 6 ∧ b ∈ rightFacet) ∨ (b.down = 6 ∧ a ∈ rightFacet))))

private instance (T : Finset (TestVertex.{u})) :
    DecidableRel (obstruction.induce (↑T : Set (TestVertex.{u}))).Adj := fun a b =>
  inferInstanceAs (Decidable (obstruction.Adj a.val b.val))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem disconnected_iff (T : Finset (TestVertex.{u})) :
    (T.card = 5 ∧ ¬ (obstruction.induce (↑T : Set TestVertex)).Connected) ↔
      T = leftFacetᶜ ∨ T = rightFacetᶜ := by
  revert T
  decide +kernel

private def leftDeleted : DisconnectedSet obstruction.{u} 5 :=
  ⟨leftFacetᶜ, (disconnected_iff _).mpr (Or.inl rfl)⟩

private def rightDeleted : DisconnectedSet obstruction.{u} 5 :=
  ⟨rightFacetᶜ, (disconnected_iff _).mpr (Or.inr rfl)⟩

private theorem obstruction_not_shellable : ¬ HasCutShelling obstruction.{u} 5 := by
  intro shelling
  obtain ⟨order, exchange⟩ :=
    (HexFour.hasCutShelling_iff_exists_exchange_order obstruction 5).mp shelling
  have different : leftDeleted.{u} ≠ rightDeleted.{u} := by
    intro h
    have hvals := congrArg Subtype.val h
    change leftFacet.{u}ᶜ = rightFacet.{u}ᶜ at hvals
    exact (by decide : leftFacet.{u}ᶜ ≠ rightFacet.{u}ᶜ) hvals
  have impossible {S T : DisconnectedSet obstruction.{u} 5} (h : order.lt S T)
      (hleft : T.val = leftFacetᶜ ∨ T.val = rightFacetᶜ) : False := by
    obtain ⟨U, _, w, _, hdiff⟩ := exchange h
    rcases (disconnected_iff U.val).mp U.property with hl | hr
    · rcases hleft with ht | ht
      · rw [hl, ht] at hdiff
        simpa using (congrArg Finset.card hdiff)
      · rw [hl, ht] at hdiff
        exact (by decide : (leftFacet.{u}ᶜ \ rightFacet.{u}ᶜ).card ≠ 1)
          (by simpa only [Finset.card_singleton] using congrArg Finset.card hdiff)
    · rcases hleft with ht | ht
      · rw [hr, ht] at hdiff
        exact (by decide : (rightFacet.{u}ᶜ \ leftFacet.{u}ᶜ).card ≠ 1)
          (by simpa only [Finset.card_singleton] using congrArg Finset.card hdiff)
      · rw [hr, ht] at hdiff
        simpa using (congrArg Finset.card hdiff)
  let := order
  exact (lt_or_gt_of_ne different).elim
    (fun h => impossible h (Or.inr rfl))
    (fun h => impossible h (Or.inl rfl))

noncomputable section

private abbrev signature : Signature.{u + 1, u, 0, u, 0} where
  Params := Type u
  State := SimpleGraph
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ := SimpleGraph
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature.{u} :=
  realize signature (fun _ _ G => G) (fun e => nomatch e)

private def replacement (V : Type u) (G : SimpleGraph V) : SimpleGraph V :=
  letI := Classical.decEq (Type u)
  if h : V = TestVertex.{u} then h.symm ▸ obstruction.{u} else G

private def rejected : Realization signature.{u} :=
  realize signature (fun _ V G => replacement V G) (fun e => nomatch e)

private abbrev law (R : Realization signature.{u}) : Prop :=
  ∀ {V : Type u} [vertexFintype : Fintype V] [vertexDecEq : DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj], G.maxDegree ≤ 3 →
    NoFourCycle G → (∀ v : V, ¬ HasFiveCycleAt G v) →
    @HasCutShelling V (R.readout () V G) 5 vertexFintype vertexDecEq

private abbrev arena : Arena := ⟨signature.{u}, law⟩

private theorem sourceEquivalence :
    (type_of% (@hasCutShelling_five_of_maxDegree_le_three.{u})) ↔ law actual.{u} :=
  Iff.rfl

private theorem rejected_law : ¬ law rejected.{u} := by
  intro h
  let G : SimpleGraph TestVertex.{u} := ⊥
  have hDegree : G.maxDegree ≤ 3 :=
    SimpleGraph.maxDegree_bot_eq_zero.le.trans (by decide)
  have hNoFour : NoFourCycle G := by
    intro w x a b _ _ hAdj _ _ _
    exact hAdj
  have hNoFive : ∀ v : TestVertex.{u}, ¬ HasFiveCycleAt G v := by
    rintro v ⟨a, b, c, d, _, hAdj, _⟩
    exact hAdj
  have shelling := @h TestVertex.{u} inferInstance inferInstance G inferInstance hDegree hNoFour hNoFive
  have replaced : rejected.{u}.readout () TestVertex.{u} G = obstruction.{u} := by
    change replacement TestVertex.{u} G = _
    simp [replacement]
  rw [replaced] at shelling
  exact obstruction_not_shellable shelling

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro role
  refine ⟨TestVertex.{u}, (⊥ : SimpleGraph TestVertex.{u}), obstruction.{u}, ?_⟩
  change (⊥ : SimpleGraph TestVertex.{u}) ≠ obstruction.{u}
  intro same
  have hAdj : obstruction.{u}.Adj ⟨0⟩ ⟨1⟩ := by decide
  rw [← same] at hAdj
  exact hAdj

private theorem sensitivity : Sensitivity arena.{u} actual := by
  constructor
  · intro i
    exact ⟨rejected, fun j h => (h (Subsingleton.elim j i)).elim,
      funext (fun e => nomatch e), rejected_law⟩
  · intro e
    exact nomatch e

def family : Registration arena.{u} (type_of% (@hasCutShelling_five_of_maxDegree_le_three.{u})) where
  actual := actual
  bridge := sourceEquivalence
  variation := ⟨sourceEquivalence.mp (@hasCutShelling_five_of_maxDegree_le_three.{u}),
    rejected, rejected_law⟩
  sensitivity := sensitivity
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@hasCutShelling_five_of_maxDegree_le_three.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `HexFive.hasCutShelling_five_of_maxDegree_le_three.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.CutComplex.FiveCutShelling.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ G => G) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.CutComplex.FiveCutShelling
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "fn", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end

end Reg.D5.S3.Combinatorics.Graph.CutComplex.FiveCutShelling
