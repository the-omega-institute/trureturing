import D5.S3.Combinatorics.Graph.Coloring.TwoListColoring
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

/-! The support bound uses the observation that the selected family is nonempty. -/

namespace Reg.D5.S3.Combinatorics.Graph.Coloring.TwoListColoring

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.Graph.Coloring.TwoListColoring
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

set_option autoImplicit false

universe u
noncomputable section

private abbrev signature : Signature where
  Params := Type u
  State V := Finset (Finset V)
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Bool
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature.{u} :=
  realize signature (fun _ _ F => @decide F.Nonempty (Classical.propDecidable _))
    (fun e => nomatch e)

private def alwaysNonempty : Realization signature.{u} :=
  realize signature (fun _ _ _ => true) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law R := open Classical in
    ∀ {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V},
      SantraTriangleClass G → ∀ {F : Finset (Finset V)}, F ⊆ G.cliqueFinset 3 →
        R.readout () V F = true → StrictSurplus F → 34 ≤ (support F).card

private theorem completeTriangle : SantraTriangleClass (⊤ : SimpleGraph (ULift.{u} (Fin 3))) := by
  refine ⟨by simp [SimpleGraph.cliqueNum_top, Nat.card_eq_fintype_card], ?_, ?_, ?_⟩
  all_goals
    rintro ⟨f⟩
    simpa using Fintype.card_le_of_injective f f.injective

private theorem rejectsAlwaysNonempty : ¬ arena.{u}.Law alwaysNonempty.{u} := by
  intro h
  have h := h completeTriangle.{u} (F := ∅) (Finset.empty_subset _) rfl
    (fun sub hs => (Finset.not_ssubset_empty sub hs).elim)
  simpa [support] using h

def nonemptyEvidence : Registration arena.{u}
    (type_of% @strictSurplus_support_card_ge_thirtyFour.{u}) where
  actual := actual
  bridge := by simp only [arena, actual, realize, decide_eq_true_eq]
  variation := ⟨by simpa only [arena, actual, realize, decide_eq_true_eq] using
    @strictSurplus_support_card_ge_thirtyFour.{u}, alwaysNonempty, rejectsAlwaysNonempty⟩
  sensitivity := ⟨fun i =>
    ⟨alwaysNonempty, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl,
      rejectsAlwaysNonempty⟩, fun e => nomatch e⟩
  dependence := by
    intro i
    refine ⟨ULift.{u} Unit, ∅, {∅}, ?_⟩
    simp [actual, realize]

def nonemptyRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@strictSurplus_support_card_ge_thirtyFour.{u}) (Realization signature.{u}) Unit Unit where
  unitName :=
    `Reg.D5.S3.Combinatorics.Graph.Coloring.TwoListColoring.nonemptyUnit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Coloring.TwoListColoring.nonemptyEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨nonemptyEvidence.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u}
    (fun _ _ F => @decide F.Nonempty (Classical.propDecidable _)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Coloring.TwoListColoring
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "domain"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Graph.Coloring.TwoListColoring
