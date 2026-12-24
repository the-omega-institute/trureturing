import D5.S3.Combinatorics.Graph.BalancedDoubleStars.FiveLeafNormalization
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! A color-degree readout for the twelve-vertex degree sum. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.BalancedDoubleStars.FiveLeafNormalization

open _root_.D5.S3.Combinatorics.Graph.BalancedDoubleStars
open ColoringConstraints FiveLeaf
open _root_.D5.S3.Combinatorics.Graph.BalancedDoubleStars.ColoringCertificates
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout
open Finset SimpleGraph LeanInformationAudit

private abbrev degreeSignature :=
  signature (Σ _ : Coloring 5, V) (fun _ => C) (fun _ => ℕ)

private def degreeActual : Realization degreeSignature :=
  realize degreeSignature (fun _ p c => degree p.1 p.2 c) (fun e => nomatch e)

private def degreeRejected : Realization degreeSignature :=
  realize degreeSignature (fun _ _ _ => 12) (fun e => nomatch e)

private def degreeArena : Arena where
  signature := degreeSignature
  Law R := ∀ (χ : Coloring 5) (x : V) {c d : C} (_ : c ≠ d),
    ∃ e : C, e ≠ c ∧ e ≠ d ∧ R.readout () ⟨χ, x⟩ c + degree χ x d + degree χ x e = 11

private theorem degreeRejected_fails : ¬ degreeArena.Law degreeRejected := by
  intro h
  obtain ⟨e, _, _, he⟩ := h (fun _ => 0) 0 (c := 0) (d := 1) (by decide)
  change 12 + degree (fun _ => 0) 0 1 + degree (fun _ => 0) 0 e = 11 at he
  omega

private theorem degreeActual_depends : ObservationalDependence degreeSignature degreeActual := by
  intro ⟨⟩
  let mono : Coloring 5 := fun _ => 0
  refine ⟨⟨mono, 0⟩, 0, 1, ?_⟩
  change degree mono 0 0 ≠ degree mono 0 1
  have h₀ : (1 : V) ∈ neighbors mono 0 0 := by
    rw [ColoringConstraints.mem_neighbors, EdgeLabeling.labelGraph_adj]
    exact ⟨by decide, rfl⟩
  have h₁ : neighbors mono 1 0 = ∅ := by
    ext y
    simp only [ColoringConstraints.mem_neighbors, EdgeLabeling.labelGraph_adj, notMem_empty,
      iff_false]
    exact fun h => (by decide : (0 : C) ≠ 1) h.2
  have hp := Finset.card_pos.mpr ⟨_, h₀⟩
  intro he
  change (neighbors mono 0 0).card = (neighbors mono 1 0).card at he
  rw [h₁, card_empty] at he
  omega

def degreeFamily : Registration degreeArena (type_of% @degree_sum_for) where
  actual := degreeActual
  bridge := Iff.rfl
  variation := ⟨degree_sum_for, degreeRejected, degreeRejected_fails⟩
  sensitivity := sensitivity _ _ _ degreeRejected_fails
  dependence := degreeActual_depends

def degreeAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@degree_sum_for) (Realization degreeSignature) Unit Unit where
  unitName := Lean.Name.str ``degree_sum_for "__information_unit"
  realizationName := ``degreeFamily
  realizationSource := none
  generated := false
  arena := .source ⟨degreeArena⟩
  objectArena := .source ⟨degreeArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source degreeArena ⟨degreeFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize degreeSignature (fun _ p c => degree p.1 p.2 c) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.BalancedDoubleStars.FiveLeafNormalization
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "body", "arg", "arg",
        "fn", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.BalancedDoubleStars.FiveLeafNormalization
