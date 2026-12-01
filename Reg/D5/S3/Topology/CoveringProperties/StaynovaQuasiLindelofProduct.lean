import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Topology.CoveringProperties.StaynovaQuasiLindelofProduct

/-!
# Closure of a selected subfamily for Staynova's interval product theorem

The state is a proposed countable subfamily of a cover of a closed set.
The readout gives the ambient closure of the union of the subfamily.
The law retains cover membership, countability and containment of the closed set.
-/

namespace Reg.D5.S3.Topology.CoveringProperties.StaynovaQuasiLindelofProduct

open Set
open _root_.D5.S3.Topology.CoveringProperties.StaynovaQuasiLindelofProduct
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

universe u

private abbrev Params := Σ X : Type u, TopologicalSpace X

private abbrev Ambient (p : Params.{u}) := unitInterval × p.1

abbrev signature : Signature where
  Params := Params.{u}
  State p := Set (Set (Ambient p))
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := Set (Ambient p)
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u} :=
  realize signature (fun _ p V => by
    letI := p.2
    exact closure (⋃₀ V)) (fun a => nomatch a)

abbrev arena : Arena where
  signature := signature.{u}
  Law r := ∀ {X : Type u} [t : TopologicalSpace X] [T2Space X]
    (_ : IsQuasiLindelof X) (F : Set (unitInterval × X)) (_ : IsClosed F)
    (U : Set (Set (unitInterval × X))) (_ : ∀ W ∈ U, IsOpen W) (_ : F ⊆ ⋃₀ U),
    ∃ V, V ⊆ U ∧ V.Countable ∧ F ⊆ r.readout () ⟨X, t⟩ V

private theorem point_quasiLindelof : IsQuasiLindelof PUnit.{u+1} := by
  intro F _ U _ hCover
  by_cases h : PUnit.unit ∈ F
  · obtain ⟨W, hW, hp⟩ := mem_sUnion.mp (hCover h)
    refine ⟨{W}, singleton_subset_iff.mpr hW, countable_singleton W, ?_⟩
    rintro ⟨⟩ _
    exact subset_closure (mem_sUnion.mpr ⟨W, mem_singleton W, hp⟩)
  · refine ⟨∅, empty_subset U, countable_empty, ?_⟩
    rintro ⟨⟩ hx
    exact (h hx).elim

private abbrev Space := unitInterval × PUnit.{u+1}
private abbrev fullCover : Set (Set Space.{u}) := {univ}

private theorem full_open : ∀ W ∈ fullCover.{u}, IsOpen W := by
  intro W hW
  rw [mem_singleton_iff.mp hW]
  exact isOpen_univ

private theorem full_covers : (univ : Set Space.{u}) ⊆ ⋃₀ fullCover.{u} := by
  intro x hx
  exact mem_sUnion.mpr ⟨univ, mem_singleton _, hx⟩

private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => ∅) (fun a => nomatch a)

private theorem rejected_law : ¬ arena.{u}.Law rejected.{u} := by
  intro h
  obtain ⟨_, _, _, hEmpty⟩ := h point_quasiLindelof univ isClosed_univ
    fullCover full_open full_covers
  exact hEmpty (mem_univ ((0 : unitInterval), PUnit.unit))

def evidence :
    Registration arena.{u} (type_of% (@staynova_unitInterval_prod.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@staynova_unitInterval_prod.{u}, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j hji
      exact (hji (Subsingleton.elim j i)).elim
    · intro a
      exact nomatch a
  dependence := by
    intro i
    let p : Params.{u} := ⟨PUnit.{u+1}, inferInstance⟩
    obtain ⟨V, _, _, hV⟩ := staynova_unitInterval_prod point_quasiLindelof univ isClosed_univ
      fullCover full_open full_covers
    refine ⟨p, V, ∅, ?_⟩
    intro h
    have hz := hV (mem_univ ((0 : unitInterval), PUnit.unit))
    change closure (⋃₀ V) = closure (⋃₀ (∅ : Set (Set Space.{u}))) at h
    rw [h, sUnion_empty, closure_empty] at hz
    exact hz

set_option linter.style.longLine false in
def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@staynova_unitInterval_prod.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Topology.CoveringProperties.StaynovaQuasiLindelofProduct.staynova_unitInterval_prod.__information_unit
  realizationName := `Reg.D5.S3.Topology.CoveringProperties.StaynovaQuasiLindelofProduct.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨evidence.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p V => by
    letI := p.2
    exact closure (⋃₀ V)) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.CoveringProperties.StaynovaQuasiLindelofProduct
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "arg", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Topology.CoveringProperties.StaynovaQuasiLindelofProduct
