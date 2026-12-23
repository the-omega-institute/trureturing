import D5.S3.Combinatorics.Graph.Hypercube.PrescribedRankAntichain
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

/-! The construction observes the rank of each selected subset. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.Hypercube.PrescribedRankAntichain

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.Graph.Hypercube.PrescribedRankAntichain
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

universe u

noncomputable section

namespace MemberRank

private abbrev signature : Signature where
  Params := Type u
  State := fun α => Finset α
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

/-- Observe the selected source operation over its full state family. -/
private def actual : Realization signature.{u} :=
  realize signature (fun _ _ => Finset.card) (fun anchor => nomatch anchor)

private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0) (fun anchor => nomatch anchor)

private abbrev arena : Arena where
  signature := signature.{u}
  Law r := ∀ {α : Type u} (U : Finset α) (k : ℕ), 1 ≤ k → 4 * k + 4 ≤ U.card →
    ∃ F : ℕ → Finset (Finset α),
      (∀ rank, 3 ≤ rank → rank ≤ U.card - 2 →
        (F rank).card = k ∧ ∀ S ∈ F rank, S ⊆ U ∧ r.readout () α S = rank) ∧
      (∀ ⦃i j : ℕ⦄ ⦃S T : Finset α⦄, S ∈ F i → T ∈ F j → S ≠ T → ¬ S ⊆ T) ∧
      (∀ rank, ¬ (3 ≤ rank ∧ rank ≤ U.card - 2) → F rank = ∅)

private theorem rejected_fails : ¬ arena.{u}.Law rejected := by
  intro h
  let U : Finset (ULift.{u} ℕ) := (Finset.range 8).map ⟨ULift.up, ULift.up_injective⟩
  have hU : 4 * 1 + 4 ≤ U.card := by simp [U]
  obtain ⟨F, hrank, _, _⟩ := h U 1 (by decide) hU
  obtain ⟨hcard, hmembers⟩ := hrank 3 (by decide) (by simp [U])
  obtain ⟨S, hS⟩ := Finset.card_pos.mp (by omega : 0 < (F 3).card)
  exact (by decide : (0 : ℕ) ≠ 3) (hmembers S hS).2

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  refine ⟨PUnit.{u + 1}, ∅, {PUnit.unit}, ?_⟩
  change (∅ : Finset PUnit.{u + 1}).card ≠ ({PUnit.unit} : Finset PUnit.{u + 1}).card
  simp

private theorem source_equivalence : (type_of% @exists_fixed_k_rank_antichain.{u}) ↔ arena.{u}.Law actual :=
  Iff.rfl

def evidence : Registration arena.{u} (type_of% @exists_fixed_k_rank_antichain.{u}) where
  actual := actual
  bridge := source_equivalence
  variation := ⟨source_equivalence.mp (by exact @exists_fixed_k_rank_antichain.{u}), rejected, rejected_fails⟩
  sensitivity := by
    constructor
    · intro role
      refine ⟨rejected, ?_, rfl, rejected_fails⟩
      intro other h
      exact (h (Subsingleton.elim other role)).elim
    · intro anchor
      exact nomatch anchor
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_fixed_k_rank_antichain.{u}) (Realization signature.{u}) Unit Unit where
  unitName := .str ``exists_fixed_k_rank_antichain "__information_unit"
  realizationName := ``evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ _ => Finset.card) (fun anchor => nomatch anchor))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Hypercube.PrescribedRankAntichain
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "body", "fn", "arg", "body", "body", "body", "arg", "body", "body", "arg", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end MemberRank

end

end Reg.D5.S3.Combinatorics.Graph.Hypercube.PrescribedRankAntichain
