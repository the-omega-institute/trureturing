import D5.S3.Combinatorics.Graph.Coloring.TwoListColoring
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

/-! The support bound uses the observation that the selected family has more triangles than support vertices. -/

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
  realize signature (fun _ _ F => @decide (support F).card < F.card (Classical.propDecidable _))
    (fun e => nomatch e)

private def alwaysSurplus : Realization signature.{u} :=
  realize signature (fun _ _ _ => true) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law R := open Classical in
    ∀ {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V},
      G.cliqueNum ≤ 3 → ¬ (SimpleGraph.cycleGraph 4).IsIndContained G →
      ¬ ((⊤ : SimpleGraph (Fin 4)) \ SimpleGraph.edge 0 1).IsIndContained G →
      ∀ {F : Finset (Finset V)}, F ⊆ G.cliqueFinset 3 →
        R.readout () V F = true → 34 ≤ (support F).card

private theorem rejectsAlwaysSurplus : ¬ arena.{u}.Law alwaysSurplus.{u} := by
  intro h
  let G : SimpleGraph (ULift.{u} (Fin 3)) := ⊤
  have hclique : G.cliqueNum ≤ 3 := by
    simp [G, SimpleGraph.cliqueNum_top, Nat.card_eq_fintype_card]
  have hnoCopy (H : SimpleGraph (Fin 4)) : ¬ H.IsIndContained G := by
    rintro ⟨f⟩
    simpa using Fintype.card_le_of_injective f f.injective
  have h := h hclique (hnoCopy _) (hnoCopy _) (F := ∅) (Finset.empty_subset _) rfl
  simpa [support] using h

def surplusEvidence : Registration arena.{u}
    (type_of% @triangleSurplus_support_card_ge_thirtyFour.{u}) where
  actual := actual
  bridge := by simp only [arena, actual, realize, decide_eq_true_eq]
  variation := ⟨by simpa only [arena, actual, realize, decide_eq_true_eq] using
    @triangleSurplus_support_card_ge_thirtyFour.{u}, alwaysSurplus, rejectsAlwaysSurplus⟩
  sensitivity := ⟨fun i =>
    ⟨alwaysSurplus, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl,
      rejectsAlwaysSurplus⟩, fun e => nomatch e⟩
  dependence := by
    intro i
    let v : ULift.{u} Unit := ⟨()⟩
    refine ⟨ULift.{u} Unit, ∅, {∅, {v}}, ?_⟩
    simp [actual, realize, support]

def surplusRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@triangleSurplus_support_card_ge_thirtyFour.{u}) (Realization signature.{u}) Unit Unit where
  unitName :=
    `Reg.D5.S3.Combinatorics.Graph.Coloring.TwoListColoring.surplusUnit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Coloring.TwoListColoring.surplusEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨surplusEvidence.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u}
    (fun _ _ F => @decide (support F).card < F.card (Classical.propDecidable _)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Coloring.TwoListColoring
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "domain"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Graph.Coloring.TwoListColoring
