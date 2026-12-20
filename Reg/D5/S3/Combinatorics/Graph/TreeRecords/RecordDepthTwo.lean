import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Combinatorics.Graph.TreeRecords.RecordDepthTwo

/-! Source-bound audit of the actual tree cardinality in the Table 4 equality. -/

open SimpleGraph DuchiLillo.DepthTwo
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

namespace Reg.D5.S3.Combinatorics.Graph.TreeRecords.RecordDepthTwo

noncomputable section

private abbrev signature : Signature where
  Params := Unit
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature :=
  realize signature (fun _ _ n => Nat.card (Trees n)) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ n => (Nat.card (Trees n)).succ) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ n : ℕ, R.readout () () n = Nat.card (Forests n)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h0 := h 0
  change (Nat.card (Trees 0)).succ = Nat.card (Forests 0) at h0
  rw [← card_eq 0] at h0
  omega

private def discreteComponents (V : Type) :
    (⊥ : SimpleGraph V).ConnectedComponent ≃ V :=
  (Equiv.ofBijective (⊥ : SimpleGraph V).connectedComponentMk
    ⟨fun _ _ h => reachable_bot.mp (ConnectedComponent.exact h), fun c => c.exists_rep⟩).symm

private theorem forest_count_zero : Nat.card (Forests 0) = 0 := by
  let : IsEmpty (Forests 0) := ⟨fun F => by
    have hpos : 0 < Nat.card F.val.ConnectedComponent := by
      rw [F.property.2]
      decide
    obtain ⟨x⟩ := (Nat.card_pos_iff.mp hpos).1
    obtain ⟨v, _⟩ := x.exists_rep
    exact Fin.elim0 v⟩
  exact Nat.card_of_isEmpty

private theorem forest_count_pos : 0 < Nat.card (Forests 2) := by
  let : Nonempty (Forests 2) :=
    ⟨⟨⊥, isAcyclic_bot, (Nat.card_congr (discreteComponents (Fin 2))).trans (Nat.card_fin 2)⟩⟩
  exact Nat.card_pos

private theorem actual_depends : ObservationalDependence signature actual := by
  intro ⟨⟩
  refine ⟨(), 0, 2, ?_⟩
  change Nat.card (Trees 0) ≠ Nat.card (Trees 2)
  rw [card_eq, card_eq, forest_count_zero]
  exact forest_count_pos.ne

def realization : Registration arena (type_of% (@card_eq)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨card_eq, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j hij
      exact (hij (Subsingleton.elim j i)).elim
    · intro i
      exact nomatch i
  dependence := actual_depends

def cardEqRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@card_eq) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Graph.TreeRecords.RecordDepthTwo.card_eq
  realizationName := `Reg.D5.S3.Combinatorics.Graph.TreeRecords.RecordDepthTwo.realization
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨realization⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => Nat.card (Trees n)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.TreeRecords.RecordDepthTwo
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }]
  }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Graph.TreeRecords.RecordDepthTwo
