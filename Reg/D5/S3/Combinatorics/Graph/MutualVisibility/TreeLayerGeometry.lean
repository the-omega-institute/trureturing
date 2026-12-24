import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Combinatorics.Graph.MutualVisibility.TreeLayerGeometry

/-! The hull inclusion observes the path hull of a finite vertex set. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.MutualVisibility.TreeLayerGeometry

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.Graph.MutualVisibility.TreeLayer

universe u

private abbrev signature : Signature where
  Params := Σ V : Type u, SimpleGraph V
  State p := Finset p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := Set p.1
  Anchor := Empty
  finiteAnchor := inferInstance

private abbrev sourceScope : Prop := type_of% (@subset_pathHull.{u})

private abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {V : Type u} (H : SimpleGraph V) (B : Finset V),
    (↑B : Set V) ⊆ R.readout () ⟨V, H⟩ B

private def actual : Realization signature.{u} :=
  realize signature (fun _ p B => pathHull p.2 B) (fun e => nomatch e)

private def reject : Realization signature.{u} :=
  realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

private def vertex : ULift.{u} (Fin 1) := ⟨0⟩

private theorem reject_law : ¬ arena.{u}.Law reject := by
  intro h
  have impossible := h (⊥ : SimpleGraph (ULift.{u} (Fin 1))) {vertex} (a := vertex)
    (Finset.mem_singleton_self _)
  exact impossible

private theorem actual_dependence : ObservationalDependence signature.{u} actual := by
  intro i
  let H : SimpleGraph (ULift.{u} (Fin 1)) := ⊥
  refine ⟨⟨_, H⟩, ∅, {vertex}, ?_⟩
  change pathHull H ∅ ≠ pathHull H {vertex}
  intro h
  have hMem : vertex ∈ pathHull H {vertex} := subset_pathHull H _ (Finset.mem_singleton_self _)
  rw [← h] at hMem
  simp [pathHull] at hMem

def hullFamily : Registration arena.{u} sourceScope.{u} where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨subset_pathHull, reject, reject_law⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨reject, fun j h => (h (Subsingleton.elim j i)).elim, rfl, reject_law⟩
    · intro e
      exact nomatch e
  dependence := actual_dependence

def hullRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, u+1, u, 0, u, 0, 0}
      (@subset_pathHull.{u}) (Realization signature.{u}) Type Unit where
  unitName := `D5.S3.Combinatorics.Graph.MutualVisibility.TreeLayer.subset_pathHull.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.MutualVisibility.TreeLayerGeometry.hullFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨hullFamily.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p B => pathHull p.2 B) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.MutualVisibility.TreeLayerGeometry
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.MutualVisibility.TreeLayerGeometry
