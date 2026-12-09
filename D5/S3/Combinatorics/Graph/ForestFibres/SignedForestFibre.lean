/- GID: D5/S3/Combinatorics/Graph/ForestFibres/SignedForestFibre
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/ForestFibres/SignedForestFibre
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Acyclic]
   utility: none
   digest: Signed fibres of actual covered successor maps on finite forests. -/

module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Lean.Elab.Tactic.Omega

/-!
# Covered successor maps on forests

The fibre consists of actual functions into `Option V`. Opposite arrows are allowed,
indegree is unrestricted, and an unmarked vertex may be a sink. The sign counts
unordered mutual edges once. The source is Ying Cao and Houshan Fu,
*Negative edge correlation in complete bipartite graphs*, arXiv:2610.36749v1,
Lemma 3.2 (CC BY 4.0). Only its fixed-forest fibre is considered here.
-/

@[expose] public section

namespace D5.S3.Combinatorics.Graph.ForestFibres.SignedForestFibre

open SimpleGraph Finset
open scoped BigOperators

variable {V : Type*} {H : SimpleGraph V} {W : Set V}

/-- The three literal conditions on the source-defined successor function. -/
def Lawful (H : SimpleGraph V) (W : Set V) (f : V → Option V) : Prop :=
  (∀ v u, f v = some u → H.Adj v u) ∧
  (∀ v ∈ W, f v = none) ∧
  (∀ u v, H.Adj u v → f u = some v ∨ f v = some u)

/-- Actual lawful functions, with no root data supplied. -/
abbrev Assignment (H : SimpleGraph V) (W : Set V) := {f : V → Option V // Lawful H W f}

/-- The graph of opposite arrows. Its edges are unordered. -/
def mutualGraph (H : SimpleGraph V) (f : Assignment H W) : SimpleGraph V where
  Adj u v := f.val u = some v ∧ f.val v = some u
  symm _ _ h := h.symm
  loopless u h := (H.loopless u) (f.property.1 u u h.1)

/-- The number of unordered mutual edges, including zero on the empty carrier. -/
noncomputable def mutualCount [Finite V] (f : Assignment H W) : ℕ :=
  Nat.card (mutualGraph H f).edgeSet

/-- The integer sign of the literal assignment. -/
noncomputable def weight [Finite V] (f : Assignment H W) : ℤ := (-1) ^ mutualCount f

/-- The finite sum over all actual lawful maps. -/
noncomputable def signedMass [Fintype V] (H : SimpleGraph V) (W : Set V) : ℤ := by
  classical
  exact ∑ f : Assignment H W, weight f

/-- Marks are separated exactly when each actual connected component has at most one. -/
def Separated (H : SimpleGraph V) (W : Set V) : Prop :=
  ∀ u ∈ W, ∀ v ∈ W, H.Reachable u v → u = v

/-- Coverage propagates backwards along a simple path terminating at a sink. -/
theorem path_to_sink_forces {f : V → Option V} (hf : Lawful H W f)
    {r : V} (hr : f r = none) {u v : V} (h : H.Adj u v) (p : H.Walk v r)
    (hp : (p.cons h).IsPath) : f u = some v := by
  have aux : ∀ {x : V} (q : H.Walk x r), q.IsPath →
      ∀ y, f x = some y → y ∈ q.support := by
    intro x q
    induction q with
    | nil => simp [hr]
    | @cons x z r hxz q ih =>
      intro hq y hy
      have hq' := (SimpleGraph.Walk.cons_isPath_iff _ _).mp hq
      have hn : f z ≠ some x := fun hx => hq'.2 (ih hq'.1 x hx)
      have hx : f x = some z := (hf.2.2 x z hxz).resolve_right hn
      have : y = z := Option.some.inj (hy.symm.trans hx)
      subst y
      exact List.mem_cons_of_mem _ q.start_mem_support
  have hp' := (SimpleGraph.Walk.cons_isPath_iff _ _).mp hp
  exact (hf.2.2 u v h).resolve_right (fun hv => hp'.2 (aux p hp'.1 u hv))

/-- Two actual covered maps with a common sink agree on its entire connected component. -/
theorem eq_of_common_sink {f g : V → Option V} (hf : Lawful H W f)
    (hg : Lawful H W g) {r x : V} (hfr : f r = none) (hgr : g r = none)
    (hx : H.Reachable x r) : f x = g x := by
  obtain ⟨p, hp⟩ := hx.exists_isPath
  cases p with
  | nil => exact hfr.trans hgr.symm
  | cons h p => exact (path_to_sink_forces hf hfr h p hp).trans
      (path_to_sink_forces hg hgr h p hp).symm

/-- A lawful map cannot have two distinct reachable sinks. -/
theorem sinks_eq_of_reachable {f : V → Option V} (hf : Lawful H W f)
    {r s : V} (hr : f r = none) (hs : f s = none) (hrs : H.Reachable r s) : r = s := by
  obtain ⟨p, hp⟩ := hrs.exists_isPath
  cases p with
  | nil => rfl
  | cons h p =>
    have hh := path_to_sink_forces hf hs h p hp
    rw [hr] at hh
    cases hh

/-- Incompatible marks make the actual fibre empty, without any acyclicity assumption. -/
theorem assignment_implies_separated (f : Assignment H W) : Separated H W := by
  intro u hu v hv huv
  exact sinks_eq_of_reachable f.property (f.property.2.1 u hu)
    (f.property.2.1 v hv) huv

/-- The unique simple path towards the selected vertex, constructed from the tree API. -/
noncomputable def rootPath (hT : H.IsTree) (r v : V) : H.Walk v r :=
  Classical.choose (hT.existsUnique_path v r)

private theorem rootPath_isPath (hT : H.IsTree) (r v : V) :
    (rootPath hT r v).IsPath := (Classical.choose_spec (hT.existsUnique_path v r)).1

private theorem rootPath_self (hT : H.IsTree) (r : V) :
    rootPath hT r r = .nil := by
  exact (Classical.choose_spec (hT.existsUnique_path r r)).2 _ .nil |>.symm

/-- The actual Option map directing each vertex towards a selected sink. -/
noncomputable def rootMap (hT : H.IsTree) (r : V) (v : V) : Option V := by
  classical
  exact if v = r then none else some (rootPath hT r v).snd

private theorem rootMap_adj_mem (hT : H.IsTree) (r : V) {u v : V}
    (huv : H.Adj u v) (hv : v ∈ (rootPath hT r u).support) :
    rootMap hT r u = some v := by
  classical
  have hne : u ≠ r := by
    intro he
    subst u
    rw [rootPath_self] at hv
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hv
    exact huv.ne hv.symm
  have hs := hT.isAcyclic.eq_snd_of_adj_start (rootPath_isPath hT r u) huv hv
  simp only [rootMap, if_neg hne, hs]

/-- Unique-path construction supplies coverage, including both orientations in its target. -/
theorem rootMap_lawful (hT : H.IsTree) (r : V) : Lawful H (∅ : Set V) (rootMap hT r) := by
  classical
  refine ⟨?_, by simp, ?_⟩
  · intro v u hv
    by_cases he : v = r
    · simp [rootMap, he] at hv
    · simp only [rootMap, if_neg he, Option.some.injEq] at hv
      subst u
      exact (rootPath hT r v).adj_snd (SimpleGraph.Walk.not_nil_of_ne he)
  · intro u v huv
    by_cases hv : v ∈ (rootPath hT r u).support
    · exact Or.inl (rootMap_adj_mem hT r huv hv)
    · right
      apply rootMap_adj_mem hT r huv.symm
      have hh := hT.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath
        (rootPath_isPath hT r v).reverse (rootPath_isPath hT r u).reverse huv.symm
        (by simpa using hv)
      simpa using hh

/-- Sink reconstruction is equality of actual functions, not a supplied classification. -/
theorem eq_rootMap_of_sink (hT : H.IsTree) {f : V → Option V} (hf : Lawful H W f)
    {r : V} (hr : f r = none) : f = rootMap hT r := by
  classical
  funext x
  apply eq_of_common_sink hf
    (show Lawful H W (rootMap hT r) from ⟨(rootMap_lawful hT r).1,
      fun v hv => by
        have he : v = r := sinks_eq_of_reachable hf (hf.2.1 v hv) hr (hT.connected v r)
        simp [rootMap, he], (rootMap_lawful hT r).2.2⟩) hr
    (by simp [rootMap]) (hT.connected x r)

end D5.S3.Combinatorics.Graph.ForestFibres.SignedForestFibre
