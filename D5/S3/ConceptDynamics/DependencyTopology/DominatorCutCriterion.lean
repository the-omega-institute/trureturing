/- GID: D5/S3/ConceptDynamics/DependencyTopology/DominatorCutCriterion
   generality: G
   mirror-B: D5/B/S3/ConceptDynamics/DependencyTopology/DominatorCutCriterion
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Dominance is exactly deletion disconnection unless the deleted vertex is both root and target. -/

import D5.S3.ConceptDynamics.DependencyTopology.DominatorCut

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.ConceptDynamics.DependencyTopology.DominatorCutCriterion
universe u

open D5.S3.ConceptDynamics.DependencyTopology.DominatorCut

/-- A directed path that avoids a vertex is a path of the relation with that vertex deleted. -/
def toDeleteVertex {V : Type u} {edge : V -> V -> Prop} {deleted : V} :
    {first last : V} -> (path : DirectedPath edge first last) ->
      ¬ path.Contains deleted -> DirectedPath (deleteVertex edge deleted) first last
  | _, _, .nil endpoint, _ => .nil endpoint
  | first, _, .step (second := second) head tail, avoids =>
      have firstDifferent : first ≠ deleted := fun same => avoids (Or.inl same.symm)
      have tailAvoids : ¬ tail.Contains deleted := fun inTail => avoids (Or.inr inTail)
      have secondDifferent : second ≠ deleted := fun same =>
        tailAvoids (same ▸ DirectedPath.contains_start tail)
      .step ⟨head, firstDifferent, secondDifferent⟩ (toDeleteVertex tail tailAvoids)

/-- In the deleted relation, a path ending at the deleted vertex is trivial. -/
private theorem start_eq_of_deleted_path_to_deleted
    {V : Type u} {edge : V -> V -> Prop} {deleted first last : V}
    (path : DirectedPath (deleteVertex edge deleted) first last) (ends : last = deleted) :
    first = deleted := by
  induction path with
  | nil endpoint => exact ends
  | step head _ inductionHypothesis => exact absurd (inductionHypothesis ends) head.2.2

theorem dominates_of_unreachable_after_delete
    {V : Type u} {root u v : V} {edge : V -> V -> Prop}
    (unreachable : ¬ Nonempty (DirectedPath (deleteVertex edge u) root v)) :
    Dominates root edge u v := by
  intro path
  exact Classical.byContradiction fun avoids => unreachable ⟨toDeleteVertex path avoids⟩

theorem dominates_iff_unreachable_after_delete
    {V : Type u} {root u v : V} {edge : V -> V -> Prop}
    (nondegenerate : u ≠ v ∨ root ≠ v) :
    Dominates root edge u v ↔ ¬ Nonempty (DirectedPath (deleteVertex edge u) root v) := by
  refine ⟨fun dominates => ?_, dominates_of_unreachable_after_delete⟩
  by_cases same : u = v
  · subst same
    rintro ⟨path⟩
    rcases nondegenerate with improper | rootDifferent
    · exact improper rfl
    · exact rootDifferent (start_eq_of_deleted_path_to_deleted path rfl)
  · exact unreachable_after_delete_of_dominates dominates same

/-- On the chain `0 → 1 → 2 → 3` with the bypass `1 → 3`, the vertex `1` dominates `3`. -/
example :
    Dominates (0 : Fin 4) (fun a b : Fin 4 => a.val + 1 = b.val ∨ (a = 1 ∧ b = 3)) 1 3 ∧
      ¬ Nonempty (DirectedPath
        (deleteVertex (fun a b : Fin 4 => a.val + 1 = b.val ∨ (a = 1 ∧ b = 3)) 1)
        (0 : Fin 4) 3) := by
  have unreachable : ¬ Nonempty (DirectedPath
      (deleteVertex (fun a b : Fin 4 => a.val + 1 = b.val ∨ (a = 1 ∧ b = 3)) 1)
      (0 : Fin 4) 3) := by
    rintro ⟨path⟩
    cases path with
    | step head _ =>
        rcases head with ⟨successor | ⟨fromOne, _⟩, _, secondDifferent⟩
        · exact secondDifferent (Fin.ext successor.symm)
        · exact absurd fromOne (by decide)
  exact ⟨(dominates_iff_unreachable_after_delete (Or.inl (by decide))).mpr unreachable,
    unreachable⟩

/-- On the same relation, the bypass keeps a path after deleting `2`, so `2` is no dominator. -/
example :
    ¬ Dominates (0 : Fin 4) (fun a b : Fin 4 => a.val + 1 = b.val ∨ (a = 1 ∧ b = 3)) 2 3 ∧
      Nonempty (DirectedPath
        (deleteVertex (fun a b : Fin 4 => a.val + 1 = b.val ∨ (a = 1 ∧ b = 3)) 2)
        (0 : Fin 4) 3) := by
  have survivor : DirectedPath
      (deleteVertex (fun a b : Fin 4 => a.val + 1 = b.val ∨ (a = 1 ∧ b = 3)) 2)
      (0 : Fin 4) 3 :=
    .step (second := 1) ⟨Or.inl rfl, by decide, by decide⟩
      (.step ⟨Or.inr ⟨rfl, rfl⟩, by decide, by decide⟩ (.nil 3))
  refine ⟨fun dominates => ?_, ⟨survivor⟩⟩
  exact ((dominates_iff_unreachable_after_delete (Or.inl (by decide))).mp dominates)
    ⟨survivor⟩

/-- When the deleted vertex is both root and target the equivalence fails for every relation. -/
example {V : Type u} (root : V) (edge : V -> V -> Prop) :
    ¬ (Dominates root edge root root ↔
      ¬ Nonempty (DirectedPath (deleteVertex edge root) root root)) :=
  fun criterion => criterion.mp dominates_self ⟨.nil root⟩

/-- When the deleted vertex is the target but not the root, both sides hold. -/
example {V : Type u} {root v : V} (edge : V -> V -> Prop) (rootDifferent : root ≠ v) :
    Dominates root edge v v ∧ ¬ Nonempty (DirectedPath (deleteVertex edge v) root v) :=
  ⟨dominates_self,
    (dominates_iff_unreachable_after_delete (Or.inr rootDifferent)).mp dominates_self⟩

#print axioms dominates_iff_unreachable_after_delete
end D5.S3.ConceptDynamics.DependencyTopology.DominatorCutCriterion
