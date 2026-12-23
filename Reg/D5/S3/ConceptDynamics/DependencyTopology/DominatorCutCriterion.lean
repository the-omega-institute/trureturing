import LeanInformationAuditInterface.Contract.Registration
import D5.S3.ConceptDynamics.DependencyTopology.DominatorCutCriterion
import Reg.Support.UniverseSingleReadout

/-! The deleted relation is the readout of both dominator criteria. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.ConceptDynamics.DependencyTopology.DominatorCutCriterion

open _root_.D5.S3.ConceptDynamics.DependencyTopology.DominatorCut
open _root_.D5.S3.ConceptDynamics.DependencyTopology.DominatorCutCriterion
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

universe u

/-- Parameters are the vertex type and the deleted vertex; the state is the original relation. -/
abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature (Σ V : Type u, V)
    (fun p => p.1 -> p.1 -> Prop) (fun p => p.1 -> p.1 -> Prop)

def actual : Realization signature.{u} :=
  realize signature (fun _ p edge => deleteVertex edge p.2) (fun a => nomatch a)

/-- The rejected readout deletes every edge. -/
def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ _ _ => False) (fun a => nomatch a)

private theorem vertex_ne {a b : Fin 3} (different : a.val ≠ b.val) :
    (ULift.up.{u} a : ULift.{u} (Fin 3)) ≠ ULift.up b :=
  fun equal => different (congrArg (fun x : ULift.{u} (Fin 3) => x.down.val) equal)

/-- With every edge present, the direct step from `0` to `1` avoids `2`. -/
private theorem third_vertex_not_dominating :
    ¬ Dominates (ULift.up.{u} (0 : Fin 3)) (fun _ _ : ULift.{u} (Fin 3) => True)
      (ULift.up 2) (ULift.up 1) := by
  intro dominates
  rcases dominates (.step trivial (.nil (ULift.up 1))) with atStart | atEnd
  · exact vertex_ne (by decide) atStart
  · exact vertex_ne (by decide) atEnd

/-- The empty relation has no path between distinct vertices. -/
private theorem empty_relation_unreachable :
    ¬ Nonempty (DirectedPath (fun _ _ : ULift.{u} (Fin 3) => False)
      (ULift.up 0) (ULift.up 1)) := by
  rintro ⟨path⟩
  cases path with
  | step head _ => exact head

/-- The relation deleted at `0` differs for the complete and the empty relation. -/
private theorem actual_dependence : ObservationalDependence signature actual.{u} := by
  intro _
  refine ⟨⟨ULift.{u} (Fin 3), ULift.up 0⟩, fun _ _ => True, fun _ _ => False, ?_⟩
  intro equal
  have atOne := congrFun (congrFun equal (ULift.up 1)) (ULift.up 1)
  change deleteVertex (fun _ _ : ULift.{u} (Fin 3) => True) (ULift.up 0)
      (ULift.up 1) (ULift.up 1) =
    deleteVertex (fun _ _ : ULift.{u} (Fin 3) => False) (ULift.up 0)
      (ULift.up 1) (ULift.up 1) at atOne
  have present : deleteVertex (fun _ _ : ULift.{u} (Fin 3) => True) (ULift.up 0)
      (ULift.up 1) (ULift.up 1) :=
    ⟨trivial, vertex_ne (by decide), vertex_ne (by decide)⟩
  exact (atOne ▸ present).1

namespace Converse

abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {V : Type u} {root u v : V} {edge : V -> V -> Prop},
    ¬ Nonempty (DirectedPath (R.readout () ⟨V, u⟩ edge) root v) -> Dominates root edge u v

/-- Deleting every edge disconnects `1` from `0`, but `2` does not dominate `1`. -/
private theorem rejected_fails : ¬ arena.{u}.Law rejected := fun law =>
  third_vertex_not_dominating
    (@law (ULift.{u} (Fin 3)) (ULift.up 0) (ULift.up 2) (ULift.up 1) (fun _ _ => True)
      empty_relation_unreachable)

def evidence : Registration arena.{u} (type_of% @dominates_of_unreachable_after_delete.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@dominates_of_unreachable_after_delete.{u}, rejected, rejected_fails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejected_fails
  dependence := actual_dependence

open LeanInformationAudit

def registration :
    Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
      (@dominates_of_unreachable_after_delete.{u}) (Realization signature.{u})
      Unit Unit where
  unitName :=
    `Reg.D5.S3.ConceptDynamics.DependencyTopology.DominatorCutCriterion.Converse.unit
  realizationName :=
    `Reg.D5.S3.ConceptDynamics.DependencyTopology.DominatorCutCriterion.Converse.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨evidence.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p edge => deleteVertex edge p.2) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.DependencyTopology.DominatorCutCriterion
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "domain", "arg", "arg", "fn", "fn",
        "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Converse

namespace Criterion

abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {V : Type u} {root u v : V} {edge : V -> V -> Prop}, u ≠ v ∨ root ≠ v ->
    (Dominates root edge u v ↔ ¬ Nonempty (DirectedPath (R.readout () ⟨V, u⟩ edge) root v))

/-- Deleting every edge disconnects `1` from `0`, but `2` does not dominate `1`. -/
private theorem rejected_fails : ¬ arena.{u}.Law rejected := fun law =>
  third_vertex_not_dominating
    ((@law (ULift.{u} (Fin 3)) (ULift.up 0) (ULift.up 2) (ULift.up 1) (fun _ _ => True)
      (Or.inl (vertex_ne (by decide)))).mpr empty_relation_unreachable)

def evidence : Registration arena.{u} (type_of% @dominates_iff_unreachable_after_delete.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@dominates_iff_unreachable_after_delete.{u}, rejected, rejected_fails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejected_fails
  dependence := actual_dependence

open LeanInformationAudit

def registration :
    Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
      (@dominates_iff_unreachable_after_delete.{u}) (Realization signature.{u})
      Unit Unit where
  unitName :=
    `Reg.D5.S3.ConceptDynamics.DependencyTopology.DominatorCutCriterion.Criterion.unit
  realizationName :=
    `Reg.D5.S3.ConceptDynamics.DependencyTopology.DominatorCutCriterion.Criterion.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨evidence.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p edge => deleteVertex edge p.2) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.DependencyTopology.DominatorCutCriterion
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "arg", "arg", "fn",
        "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Criterion

end Reg.D5.S3.ConceptDynamics.DependencyTopology.DominatorCutCriterion
