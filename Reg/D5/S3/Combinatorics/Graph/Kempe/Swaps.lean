import D5.S3.Combinatorics.Graph.Kempe.Swaps
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

/-! The color of a vertex in the second coloring is a dependent readout. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.Kempe.Swaps

open SimpleGraph LeanInformationAudit
open _root_.D5.S3.Combinatorics.Graph.Kempe
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

universe u v
noncomputable section

abbrev signature : Signature where
  Params := Σ V : Type u, Σ α : Type v, Σ G : SimpleGraph V, G.Coloring α
  State p := p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := p.2.1
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u, v} :=
  realize signature (fun _ p x => p.2.2.2 x) (fun e => nomatch e)

def rejected : Realization signature.{u, v} :=
  realize signature (fun _ p x => p.2.2.2 (Classical.choice ⟨x⟩)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u, v}
  Law R :=
    ∀ {V : Type u} {α : Type v} {G : SimpleGraph V} [DecidableEq α] {C D : G.Coloring α},
      (∀ a b : α, a ≠ b → (G.induce (twoColors C a b)).Preconnected) →
      Equivalent C D → ∃ σ : Equiv.Perm α, ∀ x : V, R.readout () ⟨V, α, G, D⟩ x = σ (C x)

private def testColoring : (⊤ : SimpleGraph (ULift.{u} Bool)).Coloring (ULift.{v} Bool) :=
  Coloring.mk (fun x => ⟨x.down⟩) (fun h e =>
    (top_adj _ _).1 h (ULift.ext (congrArg (fun x : ULift.{v} Bool => x.down) e)))

private theorem rejected_fails : ¬ arena.{u, v}.Law rejected := by
  intro h
  let C := testColoring.{u, v}
  have hpre (a b : ULift.{v} Bool) (_ : a ≠ b) :
      ((⊤ : SimpleGraph (ULift.{u} Bool)).induce (twoColors C a b)).Preconnected := by
    classical
    intro x y
    by_cases he : x = y
    · exact he ▸ Reachable.rfl
    · exact Adj.reachable ((top_adj _ _).mpr (fun he' => he (Subtype.ext he')))
  obtain ⟨σ, hσ⟩ := h (C := C) (D := C) hpre Relation.ReflTransGen.refl
  have he := (hσ ⟨false⟩).symm.trans (hσ ⟨true⟩)
  exact Bool.false_ne_true (congrArg ULift.down (σ.injective he))

private theorem dependence : ObservationalDependence signature.{u, v} actual := by
  intro i
  refine ⟨⟨ULift Bool, ULift Bool, ⊤, testColoring⟩, ⟨false⟩, ⟨true⟩, ?_⟩
  exact fun he => Bool.false_ne_true (congrArg ULift.down he)

def evidence : Registration arena.{u, v} (type_of% (@exists_perm_of_equivalent.{u, v})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_perm_of_equivalent, rejected, rejected_fails⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨rejected, fun j he => (he (Subsingleton.elim j i)).elim, rfl, rejected_fails⟩
    · intro e
      exact nomatch e
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_perm_of_equivalent.{u, v}) (Realization signature.{u, v}) Unit Unit where
  unitName := .str ``exists_perm_of_equivalent "__information_unit"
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
  readout := some (realize signature (fun _ p x => p.2.2.2 x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Kempe.Swaps
    definition := none
    coordinates := #[0, 1, 2, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg",
        "body", "body", "fn", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Graph.Kempe.Swaps
