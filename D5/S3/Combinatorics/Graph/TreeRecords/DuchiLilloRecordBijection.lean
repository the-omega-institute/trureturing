/- GID: D5/S3/Combinatorics/Graph/TreeRecords/DuchiLilloRecordBijection
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/TreeRecords/DuchiLilloRecordBijection
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Acyclic]
   utility: none
   digest: Direct bijection in the graph-tree form of Duchi et al. Corollary 3.7. -/

import D5.S3.Combinatorics.Graph.TreeRecords.AttachmentRotation
import Mathlib.Combinatorics.SimpleGraph.Acyclic

set_option autoImplicit false

namespace DuchiLillo

open Function

variable {n : ℕ}

namespace Tree
variable (T : Tree n)

section Graph

open SimpleGraph

/-- Forget the orientation and omit the formal self-parent at 0. -/
def graph : SimpleGraph (Label n) where
  Adj x y := x ≠ y ∧ (T.parent x = y ∨ T.parent y = x)
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

private theorem adj_parent {x : Label n} (hx : x ≠ 0) : T.graph.Adj x (T.parent x) :=
  ⟨fun h => (ne_of_gt (T.height_parent_lt hx)) (congrArg T.height h), Or.inl rfl⟩

def rootWalk (T : Tree n) (x : Label n) : T.graph.Walk x 0 :=
  if hx : x = 0 then hx ▸ .nil else .cons (T.adj_parent hx) (rootWalk T (T.parent x))
termination_by T.height x
decreasing_by exact T.height_parent_lt hx

private def rootMapCoordinates : Tree n ≃ CayleyParent.RootMap (0 : Label n) where
  toFun T := ⟨T.parent, T.parent_zero, T.reaches_zero⟩
  invFun f := ⟨f.val, f.prop.1, f.prop.2⟩
  left_inv T := by cases T; rfl
  right_inv f := by cases f; rfl

private theorem rootMap_graph :
    (CayleyParent.toTree 0 (rootMapCoordinates T)).val = T.graph := by
  ext x y
  change ((x ≠ 0 ∧ T.parent x = y) ∨ (y ≠ 0 ∧ T.parent y = x)) ↔
    x ≠ y ∧ (T.parent x = y ∨ T.parent y = x)
  constructor
  · rintro (⟨hx, h⟩ | ⟨hy, h⟩)
    · exact h ▸ T.adj_parent hx
    · exact h ▸ (T.adj_parent hy).symm
  · rintro ⟨hne, h | h⟩
    · refine Or.inl ⟨?_, h⟩
      rintro rfl
      exact hne (T.parent_zero.symm.trans h)
    · refine Or.inr ⟨?_, h⟩
      rintro rfl
      exact hne (h.symm.trans T.parent_zero)

theorem graph_connected : T.graph.Connected where
  preconnected u v := (T.rootWalk u).reachable.trans (T.rootWalk v).reachable.symm
  nonempty := ⟨0⟩

theorem graph_isTree : T.graph.IsTree := by
  refine ⟨T.graph_connected, ?_⟩
  rw [← T.rootMap_graph]
  exact (CayleyParent.toTree 0 (rootMapCoordinates T)).prop.isAcyclic

theorem graph_injective : Injective (graph : Tree n → SimpleGraph (Label n)) := by
  intro A B h
  apply rootMapCoordinates.injective
  apply (CayleyParent.rootMapEquiv (0 : Label n)).symm.injective
  exact Subtype.ext (A.rootMap_graph.trans (h.trans B.rootMap_graph.symm))

/-- The parent-map carrier is equivalent to graph trees on the same labels,
rooted at the same vertex 0. The forward map is the existing undirected graph. -/
noncomputable def graphEquiv : Tree n ≃ {G : SimpleGraph (Label n) // G.IsTree} := by
  let e := rootMapCoordinates.trans (CayleyParent.rootMapEquiv (0 : Label n)).symm
  have right_inv (G : {G : SimpleGraph (Label n) // G.IsTree}) :
      (⟨(e.symm G).graph, (e.symm G).graph_isTree⟩ :
        {G : SimpleGraph (Label n) // G.IsTree}) = G :=
    (Subtype.ext (e.symm G).rootMap_graph).symm.trans (e.apply_symm_apply G)
  exact {
    toFun := fun T => ⟨T.graph, T.graph_isTree⟩
    invFun := e.symm
    left_inv := fun T =>
      graph_injective (congrArg Subtype.val (right_inv ⟨T.graph, T.graph_isTree⟩))
    right_inv := right_inv }

theorem mem_rootWalk_iff {x y : Label n} :
    y ∈ (T.rootWalk x).support ↔ Reaches T.parent x y := by
  induction x using (measure T.height).wf.induction with
  | h x ih =>
    by_cases hx : x = 0
    · subst x
      rw [rootWalk, dite_eq_left rfl, Walk.support_nil, List.mem_singleton]
      constructor
      · rintro rfl
        exact CayleyParent.hits_refl _ _
      · rintro ⟨k, hk⟩
        exact hk.symm.trans (iterate_fixed T.parent_zero k)
    · rw [rootWalk, dite_eq_right hx, Walk.support_cons, List.mem_cons,
        ih (T.parent x) (T.height_parent_lt hx)]
      exact ⟨fun h => h.elim (fun he => he.symm ▸ CayleyParent.hits_refl _ _)
        (fun hr => CayleyParent.hits_trans (CayleyParent.hits_step _ _) hr), Reaches.eq_or_parent⟩

theorem rootWalk_isPath (x : Label n) : (T.rootWalk x).IsPath := by
  induction x using (measure T.height).wf.induction with
  | h x ih =>
    by_cases hx : x = 0
    · subst x
      rw [rootWalk, dite_eq_left rfl]
      exact Walk.IsPath.nil
    · rw [rootWalk, dite_eq_right hx, Walk.cons_isPath_iff]
      exact ⟨ih (T.parent x) (T.height_parent_lt hx),
        fun h => T.not_reaches_from_parent_self hx (T.mem_rootWalk_iff.mp h)⟩

end Graph
end Tree

namespace GraphTree

open SimpleGraph

/-- A strict ancestor is a different vertex on the unique path to 0. -/
def StrictAncestor (G : SimpleGraph (Label n)) (a b : Label n) : Prop :=
  a ≠ b ∧ ∃ p : G.Walk b 0, p.IsPath ∧ a ∈ p.support

def Record (G : SimpleGraph (Label n)) (x : Label n) : Prop :=
  x ≠ 0 ∧ ∀ y, StrictAncestor G y x → y < x

def DoublyRecordCovering (G : SimpleGraph (Label n)) (a b : Label n) : Prop :=
  Record G a ∧ Record G b ∧ a < b ∧
    (¬ ∃ c, Record G c ∧ a < c ∧ c < b) ∧ StrictAncestor G a b

def NoPair (G : SimpleGraph (Label n)) : Prop := ∀ a b, ¬ DoublyRecordCovering G a b

theorem strictAncestor_graph_iff (T : Tree n) {a b : Label n} (hb : b ≠ 0) :
    StrictAncestor T.graph a b ↔ Reaches T.parent (T.parent b) a := by
  constructor
  · rintro ⟨hne, p, hp, ha⟩
    have he := (T.graph_isTree.existsUnique_path b 0).unique hp (T.rootWalk_isPath b)
    rw [he] at ha
    exact (T.mem_rootWalk_iff.mp ha).eq_or_parent.resolve_left hne
  · intro hr
    have hne : a ≠ b := fun he => T.not_reaches_from_parent_self hb (he ▸ hr)
    exact ⟨hne, T.rootWalk b, T.rootWalk_isPath b,
      T.mem_rootWalk_iff.mpr (CayleyParent.hits_trans (CayleyParent.hits_step _ _) hr)⟩

theorem record_graph_iff (T : Tree n) (x : Label n) : Record T.graph x ↔ T.Record x :=
  ⟨fun ⟨hx, h⟩ => ⟨hx, fun y hy => h y ((strictAncestor_graph_iff T hx).mpr hy)⟩,
    fun ⟨hx, h⟩ => ⟨hx, fun y hy => h y ((strictAncestor_graph_iff T hx).mp hy)⟩⟩

theorem pair_graph_iff (T : Tree n) (a b : Label n) :
    DoublyRecordCovering T.graph a b ↔ T.DoublyRecordCovering a b := by
  simp only [DoublyRecordCovering, Tree.DoublyRecordCovering, record_graph_iff]
  by_cases hb : b = 0
  · have hn : ¬ T.Record b := fun hr => hr.1 hb
    simp [hn]
  · rw [strictAncestor_graph_iff T hb]

theorem noPair_graph_iff (T : Tree n) : NoPair T.graph ↔ T.NoPair := by
  simp only [NoPair, Tree.NoPair, pair_graph_iff]

theorem largest_adj_root_iff (T : Tree (n + 1)) :
    T.graph.Adj (Fin.last (n + 1)) 0 ↔ T.parent (Fin.last (n + 1)) = 0 := by
  have hlast : (Fin.last (n + 1) : Label (n + 1)) ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
  change Fin.last (n + 1) ≠ 0 ∧
    (T.parent (Fin.last (n + 1)) = 0 ∨ T.parent 0 = Fin.last (n + 1)) ↔ _
  simp [hlast, hlast.symm, T.parent_zero]

/-- Corollary 3.7 on connected acyclic graphs with root fixed at 0. -/
noncomputable def directBijection (m : ℕ) :
    {G : {G : SimpleGraph (Label (m + 1)) // G.IsTree} // NoPair G.val} ≃
    {G : {G : SimpleGraph (Label (m + 1)) // G.IsTree} //
      G.val.Adj (Fin.last (m + 1)) 0} :=
  let source := Tree.graphEquiv.subtypeEquiv (fun T => (noPair_graph_iff T).symm)
  let target := Tree.graphEquiv.subtypeEquiv (fun T => (largest_adj_root_iff T).symm)
  source.symm.trans ((Tree.directBijection m).trans target)

/-- The direct bijection requested in Section 6, item 1 of arXiv:2601.07938v1. -/
theorem result (m : ℕ) :
    Nonempty ({G : {G : SimpleGraph (Label (m + 1)) // G.IsTree} // NoPair G.val} ≃
      {G : {G : SimpleGraph (Label (m + 1)) // G.IsTree} //
        G.val.Adj (Fin.last (m + 1)) 0}) :=
  ⟨directBijection m⟩

theorem corollary_3_7 (m : ℕ) :
    Nat.card {G : {G : SimpleGraph (Label (m + 1)) // G.IsTree} // NoPair G.val} =
    Nat.card {G : {G : SimpleGraph (Label (m + 1)) // G.IsTree} //
      G.val.Adj (Fin.last (m + 1)) 0} :=
  (result m).elim Nat.card_congr

end GraphTree

end DuchiLillo
