/- GID: D5/S3/Combinatorics/Graph/UnicyclicMinimization/AttachmentPathCore
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Derives local restrictions on the rooted attachments of a minimizer. -/

import D5.S3.Combinatorics.Graph.UnicyclicMinimization.CycleRootMove
import D5.S3.Combinatorics.Graph.UnicyclicMinimization.CutChildMove
import D5.S3.Combinatorics.Graph.UnicyclicMinimization.ForestLeaves

open SimpleGraph
open Relation (ReflTransGen)
open D5.S3.Combinatorics.Graph.ZeroForcing.Unicyclic (UniqueCycle)
open D5.S3.Combinatorics.Graph.ZeroForcing.Unicyclic (residual residual_adj_or_cycle_edge off_cycle_isBridge root root_mem_support reachable_root root_eq_of_reachable root_eq_self depth Child Descendant depth_eq_zero_iff residual_adj_iff_child child_parent_unique child_has_parent descendant_root descendant_depth_le descendant_of_root)
open D5.S3.Combinatorics.Graph.UnicyclicMinimization (cut_of_incident_bridge)
open D5.S3.Combinatorics.Graph.UnicyclicMinimization (childless_noncut)

namespace D5.S3.Combinatorics.Graph.UnicyclicMinimization

universe v

variable {V : Type v} [Finite V] {G : SimpleGraph V}

/-- Fixed order and fixed cut count, over all finite vertex types. -/
def IsMinimizer (G : SimpleGraph V) : Prop :=
  ∀ {W : Type v} [Finite W] (H : SimpleGraph W),
    IsUnicyclic H → Nat.card W = Nat.card V → cutCount H = cutCount G →
    connectedSetCount G ≤ connectedSetCount H

namespace IsMinimizer

theorem no_three_cut_bridge_neighbors (hmin : IsMinimizer G) (hG : IsUnicyclic G)
    {u : V} (neighbors : Fin 3 → V) (hinj : Function.Injective neighbors)
    (h : ∀ i, G.Adj u (neighbors i) ∧ G.IsBridge s(u, neighbors i) ∧
      D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score.IsCut G (neighbors i)) : False := by
  obtain ⟨i, j, _, _, _, _, _, _, _, hU, _, hcut, hlt⟩ := move_cut_child hG neighbors hinj h
  exact (Nat.not_lt_of_ge (hmin _ hU rfl hcut)) hlt

theorem no_interior_leaf (hmin : IsMinimizer G) (hG : IsUnicyclic G)
    {l u x y : V} (hlu : G.Adj l u) (hleaf : ∀ w, G.Adj l w → w = u)
    (hxy : x ≠ y) (hxu : G.Adj x u) (huy : G.Adj u y)
    (bx : G.IsBridge s(x, u)) (by' : G.IsBridge s(u, y))
    (hx : D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score.IsCut G x) (hy : D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score.IsCut G y) : False := by
  obtain ⟨v, _, hU, _, hcut, hlt⟩ := move_interior_leaf hG hlu hleaf hxy hxu huy bx by' hx hy
  exact (Nat.not_lt_of_ge (hmin _ hU rfl hcut)) hlt

theorem no_interior_cycle_root (hmin : IsMinimizer G) (hG : IsUnicyclic G)
    {a u x y : V} {cycle : G.Walk a a} (hc : UniqueCycle cycle) (hu : u ∈ cycle.support)
    (hxy : x ≠ y) (hxu : (G.deleteEdges cycle.edgeSet).Adj x u)
    (huy : (G.deleteEdges cycle.edgeSet).Adj u y)
    (hx : D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score.IsCut G x) (hy : D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score.IsCut G y) : False := by
  obtain ⟨v, _, _, _, hU, _, hcut, hlt⟩ := move_interior_cycle_root hG hc hu hxy hxu huy hx hy
  exact (Nat.not_lt_of_ge (hmin _ hU rfl hcut)) hlt

end IsMinimizer

namespace AttachmentPath

variable {a : V} {cycle : G.Walk a a} (hG : IsUnicyclic G) (hc : UniqueCycle cycle)

include hc

set_option linter.unusedSectionVars false in
theorem root_eq_iff_mem_attachment {u v : V} (hu : u ∈ cycle.support) :
    root cycle hG.1 v = u ↔ v ∈ cycleAttachment cycle u := by
  change _ ↔ (residual cycle).connectedComponentMk v = (residual cycle).connectedComponentMk u
  rw [ConnectedComponent.eq]
  exact ⟨fun h => h ▸ reachable_root hG.1 v,
    fun h => (root_eq_of_reachable hc hG.1 h).trans (root_eq_self hc hG.1 hu)⟩

theorem child_off_cycle {u v : V} (h : Child cycle hG.1 u v) :
    v ∉ cycle.support := by
  intro hv
  have hz := (depth_eq_zero_iff (hG := hG.1) hc v).mpr hv
  have hd := h.2
  omega

set_option linter.unusedSectionVars false in
private theorem child_bridge {u v : V} (h : Child cycle hG.1 u v) :
    G.IsBridge s(u, v) := by
  exact off_cycle_isBridge hc h.1

theorem cut_of_child {u v : V} (h : Child cycle hG.1 u v) :
    D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score.IsCut G u := by
  classical
  by_cases hu : u ∈ cycle.support
  · let p := cycle.rotate u hu
    have hp := hc.1.rotate hu
    have hM := (cycle.mem_support_rotate_iff u hu).mp (p.getVert_mem_support 1)
    have hadj := p.adj_snd hp.not_nil
    have hne : v ≠ p.snd := fun e => child_off_cycle hG hc h (e.symm ▸ hM)
    exact cut_of_incident_bridge hne
      (deleteEdges_adj.mp h.1).1.symm hadj
      (by rw [Sym2.eq_swap]; exact child_bridge hG hc h)
  · obtain ⟨w, hw, _⟩ := child_has_parent (hG := hG.1) hc hu
    have hne : w ≠ v := by
      intro e
      subst w
      have h₁ := hw.2
      have h₂ := h.2
      omega
    exact cut_of_incident_bridge hne (deleteEdges_adj.mp hw.1).1
      (deleteEdges_adj.mp h.1).1 (child_bridge hG hc hw)

theorem leaf_of_no_child {v p : V} (hp : Child cycle hG.1 p v)
    (hn : ∀ w, ¬ Child cycle hG.1 v w) :
    ∀ w, G.Adj v w → w = p := by
  intro w hadj
  rcases residual_adj_or_cycle_edge.mp hadj with hd | he
  · exact child_parent_unique hc (((residual_adj_iff_child hc).mp hd).resolve_left (hn w)) hp
  · exact (child_off_cycle hG hc hp (cycle.fst_mem_support_of_mem_edges he)).elim

theorem cut_iff_child (v : V) :
    D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score.IsCut G v ↔ ∃ w, Child cycle hG.1 v w := by
  constructor
  · intro hvCut
    by_contra! h
    have hlen : cycle.length = (cycle.length - 3) + 3 := by
      have := hc.1.isCircuit.three_le_length
      omega
    exact hvCut (childless_noncut hc hlen hG h)
  · rintro ⟨w, hw⟩
    exact cut_of_child hG hc hw

include hG in
/-- A cycle root is cut exactly when its native attachment has another vertex. -/
theorem root_cut_iff_active {u : V} (hu : u ∈ cycle.support) :
    D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score.IsCut G u ↔ ∃ v ∈ cycleAttachment cycle u, v ≠ u := by
  rw [cut_iff_child hG hc]
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨v, ?_, hv.1.ne.symm⟩
    exact ((residual cycle).connectedComponentMk u).mem_supp_of_adj_mem_supp
      ConnectedComponent.connectedComponentMk_mem hv.1
  · rintro ⟨v, hv, hne⟩
    have h := descendant_of_root (hG := hG.1) hc v
    rw [(root_eq_iff_mem_attachment hG hc hu).mpr hv] at h
    rcases ReflTransGen.cases_head h with e | ⟨w, hw, _⟩
    · exact (hne e.symm).elim
    · exact ⟨w, hw⟩

/-- Minimizability on the original vertex type suffices for uniqueness of cut children. -/
theorem cut_child_unique (hmin : IsMinimizer G) {u x y : V}
    (hx : Child cycle hG.1 u x) (hy : Child cycle hG.1 u y)
    (hxCut : D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score.IsCut G x) (hyCut : D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score.IsCut G y) : x = y := by
  classical
  by_contra hxy
  by_cases hu : u ∈ cycle.support
  · exact hmin.no_interior_cycle_root hG hc hu hxy hx.1.symm hy.1 hxCut hyCut
  · obtain ⟨p, hp, _⟩ := child_has_parent (hG := hG.1) hc hu
    have parent_ne {z : V} (hz : Child cycle hG.1 u z) : p ≠ z := by
      intro e
      subst p
      have h₁ := hp.2
      have h₂ := hz.2
      omega
    have hp' : G.IsBridge s(u, p) := by rw [Sym2.eq_swap]; exact child_bridge hG hc hp
    let neighbors : Fin 3 → V := ![p, x, y]
    have hinj : Function.Injective neighbors := by
      intro i j e
      fin_cases i <;> fin_cases j <;>
        simp_all [neighbors, parent_ne hx, parent_ne hy, (parent_ne hx).symm,
          (parent_ne hy).symm]
    apply hmin.no_three_cut_bridge_neighbors hG neighbors hinj
    intro i
    fin_cases i
    · exact ⟨(deleteEdges_adj.mp hp.1).1.symm, hp', cut_of_child hG hc hp⟩
    · exact ⟨(deleteEdges_adj.mp hx.1).1, child_bridge hG hc hx, hxCut⟩
    · exact ⟨(deleteEdges_adj.mp hy.1).1, child_bridge hG hc hy, hyCut⟩

theorem no_leaf_at_internal (hmin : IsMinimizer G) {u y l : V}
    (hu : u ∉ cycle.support) (hy : Child cycle hG.1 u y) (hyCut : D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score.IsCut G y)
    (hl : Child cycle hG.1 u l) (hlCut : ¬ D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score.IsCut G l) : False := by
  obtain ⟨p, hp, _⟩ := child_has_parent (hG := hG.1) hc hu
  have hpy : p ≠ y := by
    intro e
    subst p
    have h₁ := hp.2
    have h₂ := hy.2
    omega
  have hn (w : V) : ¬ Child cycle hG.1 l w := fun hw => hlCut (cut_of_child hG hc hw)
  exact hmin.no_interior_leaf hG (deleteEdges_adj.mp hl.1).1.symm
    (leaf_of_no_child hG hc hl hn) hpy (deleteEdges_adj.mp hp.1).1
    (deleteEdges_adj.mp hy.1).1 (child_bridge hG hc hp) (child_bridge hG hc hy)
    (cut_of_child hG hc hp) hyCut

end AttachmentPath
end D5.S3.Combinatorics.Graph.UnicyclicMinimization
