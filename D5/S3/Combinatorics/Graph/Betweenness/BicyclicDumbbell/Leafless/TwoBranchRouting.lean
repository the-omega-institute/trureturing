/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Leafless/TwoBranchRouting
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Leafless/LeaflessIsomorphism
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Analyze geodesic routing between the two branch vertices. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Leafless.TwoBranches
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Leafless.Separation

open SimpleGraph MostafaWedge
open scoped Sym2

namespace MostafaTwoBranches

set_option autoImplicit false
variable {V : Type*} {G : SimpleGraph V} {u v : V}

/-- The two attachment vertices separate each cycle from the rest of the graph.
This uses the native subgraphs on the supports of the three pieces. -/
theorem attached_separations (c : G.Walk u u) (d : G.Walk v v) (p : G.Path u v)
    (hcd : ∀ x, x ∈ c.support → x ∉ d.support)
    (hcp : ∀ x, x ∈ c.support → x ∈ p.val.support → x = u)
    (hdp : ∀ x, x ∈ d.support → x ∈ p.val.support → x = v)
    (hcover : c.edgeSet ∪ d.edgeSet ∪ p.val.edgeSet = G.edgeSet) :
    Separates c.toSubgraph (p.val.toSubgraph ⊔ d.toSubgraph) u ∧
    Separates d.toSubgraph (p.val.toSubgraph ⊔ c.toSubgraph) v := by
  have adj_cover {a b : V} (hab : G.Adj a b) :
      c.toSubgraph.Adj a b ∨ d.toSubgraph.Adj a b ∨ p.val.toSubgraph.Adj a b := by
    have he := G.mem_edgeSet.mpr hab
    rw [← hcover, ← c.edgeSet_toSubgraph, ← d.edgeSet_toSubgraph, ← p.val.edgeSet_toSubgraph] at he
    rcases he with (hc | hd) | hp
    · exact Or.inl (c.toSubgraph.mem_edgeSet.mp hc)
    · exact Or.inr (Or.inl (d.toSubgraph.mem_edgeSet.mp hd))
    · exact Or.inr (Or.inr (p.val.toSubgraph.mem_edgeSet.mp hp))
  constructor
  · constructor
    · intro a b hab
      rw [Subgraph.sup_adj]
      exact (adj_cover hab).imp_right Or.symm
    · intro x hxc hx
      have hxc' := c.mem_verts_toSubgraph.mp hxc
      rcases hx with hxp | hxd
      · exact hcp x hxc' (p.val.mem_verts_toSubgraph.mp hxp)
      · exact (hcd x hxc' (d.mem_verts_toSubgraph.mp hxd)).elim
  · constructor
    · intro a b hab
      rw [Subgraph.sup_adj]
      rcases adj_cover hab with hc | hd | hp
      · exact Or.inr (Or.inr hc)
      · exact Or.inl hd
      · exact Or.inr (Or.inl hp)
    · intro x hxd hx
      have hxd' := d.mem_verts_toSubgraph.mp hxd
      rcases hx with hxp | hxc
      · exact hdp x hxd' (p.val.mem_verts_toSubgraph.mp hxp)
      · exact (hcd x (c.mem_verts_toSubgraph.mp hxc) hxd').elim

/-- A simple path with endpoints on the same cycle stays there. A walk between
the two cycles visits both attachments. In particular these rules apply to
native shortest walks. -/
theorem attached_cycle_routing (c : G.Walk u u) (d : G.Walk v v) (p : G.Path u v)
    (hcd : ∀ x, x ∈ c.support → x ∉ d.support)
    (hcp : ∀ x, x ∈ c.support → x ∈ p.val.support → x = u)
    (hdp : ∀ x, x ∈ d.support → x ∈ p.val.support → x = v)
    (hcover : c.edgeSet ∪ d.edgeSet ∪ p.val.edgeSet = G.edgeSet) :
    (∀ {a b : V} (q : G.Path a b), a ∈ c.support → b ∈ c.support →
      q.val.toSubgraph ≤ c.toSubgraph) ∧
    (∀ {a b : V} (q : G.Path a b), a ∈ d.support → b ∈ d.support →
      q.val.toSubgraph ≤ d.toSubgraph) ∧
    (∀ {a b : V} (q : G.Walk a b), a ∈ c.support → b ∈ d.support →
      u ∈ q.support ∧ v ∈ q.support) := by
  obtain ⟨hleft, hright⟩ := attached_separations c d p hcd hcp hdp hcover
  refine ⟨?_, ?_, ?_⟩
  · intro a b q ha hb
    exact hleft.path_le q.val q.property (c.mem_verts_toSubgraph.mpr ha) (c.mem_verts_toSubgraph.mpr hb)
  · intro a b q ha hb
    exact hright.path_le q.val q.property (d.mem_verts_toSubgraph.mpr ha) (d.mem_verts_toSubgraph.mpr hb)
  · intro a b q ha hb
    have hbu : b ≠ u := fun he => hcd u c.start_mem_support (he ▸ hb)
    have hav : a ≠ v := fun he => hcd v (he ▸ ha) d.start_mem_support
    refine ⟨hleft.hub_mem_cross q (c.mem_verts_toSubgraph.mpr ha)
      (Or.inr (d.mem_verts_toSubgraph.mpr hb)) hbu, ?_⟩
    have hv := hright.hub_mem_cross q.reverse (d.mem_verts_toSubgraph.mpr hb)
      (Or.inr (c.mem_verts_toSubgraph.mpr ha)) hav
    simpa only [Walk.support_reverse, List.mem_reverse] using hv

/-- Every simple path between the two attachments uses only connector edges. -/
theorem branch_path_edges_subset_connector (c : G.Walk u u) (d : G.Walk v v) (p : G.Path u v)
    (hcd : ∀ x, x ∈ c.support → x ∉ d.support)
    (hcp : ∀ x, x ∈ c.support → x ∈ p.val.support → x = u)
    (hdp : ∀ x, x ∈ d.support → x ∈ p.val.support → x = v)
    (hdisj : Disjoint c.edgeSet d.edgeSet)
    (hcover : c.edgeSet ∪ d.edgeSet ∪ p.val.edgeSet = G.edgeSet) (q : G.Path u v) :
    q.val.edgeSet ⊆ p.val.edgeSet := by
  obtain ⟨hleft, hright⟩ := attached_separations c d p hcd hcp hdp hcover
  have hleLeft := hleft.swap.path_le q.val q.property
    (Or.inl p.val.start_mem_verts_toSubgraph) (Or.inl p.val.end_mem_verts_toSubgraph)
  have hleRight := hright.swap.path_le q.val q.property
    (Or.inl p.val.start_mem_verts_toSubgraph) (Or.inl p.val.end_mem_verts_toSubgraph)
  intro e he
  rw [← q.val.edgeSet_toSubgraph] at he
  have eLeft := SimpleGraph.Subgraph.edgeSet_mono hleLeft he
  have eRight := SimpleGraph.Subgraph.edgeSet_mono hleRight he
  rw [Subgraph.edgeSet_sup, p.val.edgeSet_toSubgraph, d.edgeSet_toSubgraph] at eLeft
  rw [Subgraph.edgeSet_sup, p.val.edgeSet_toSubgraph, c.edgeSet_toSubgraph] at eRight
  exact eLeft.elim id fun hed => eRight.resolve_right fun hec => Set.disjoint_left.mp hdisj hec hed

/-- The attached-cycle and theta configurations cannot occur in the same graph. -/
theorem attachedCycles_not_thetaPaths (h : AttachedCycles G u v) : ¬ ThetaPaths G u v := by
  classical
  obtain ⟨c, d, p, _, _, hcd, hcp, hdp, hcdE, _, _, hcover⟩ := h
  have huv : u ≠ v := fun he => hcd u c.start_mem_support (he ▸ d.start_mem_support)
  rintro ⟨q, r, s, _, _, _, hqr, _, _, _⟩
  have subsets := branch_path_edges_subset_connector c d p hcd hcp hdp hcdE hcover
  have hq : q.val.edgeSet ⊆ p.val.edgeSet := subsets q
  have hr : r.val.edgeSet ⊆ p.val.edgeSet := subsets r
  have hqAdj := q.val.toSubgraph_adj_snd (Walk.not_nil_of_ne huv)
  have hrAdj := r.val.toSubgraph_adj_snd (Walk.not_nil_of_ne huv)
  have hqEdge := q.val.edgeSet_toSubgraph ▸ q.val.toSubgraph.mem_edgeSet.mpr hqAdj
  have hrEdge := r.val.edgeSet_toSubgraph ▸ r.val.toSubgraph.mem_edgeSet.mpr hrAdj
  have hfirst (a : G.Path u v) (ha : a.val.edgeSet ⊆ p.val.edgeSet) :
      p.val.snd = a.val.snd := by
    apply p.property.snd_of_toSubgraph_adj
    apply p.val.toSubgraph.mem_edgeSet.mp
    rw [p.val.edgeSet_toSubgraph]
    apply ha
    rw [← a.val.edgeSet_toSubgraph]
    exact a.val.toSubgraph.mem_edgeSet.mpr (a.val.toSubgraph_adj_snd (Walk.not_nil_of_ne huv))
  have he := (hfirst q hq).symm.trans (hfirst r hr)
  exact Set.disjoint_left.mp hqr hqEdge (he.symm ▸ hrEdge)

/-- The two-degree-three profile admits exactly one of the two configurations. -/
theorem classify_exclusive [Fintype V] [DecidableRel G.Adj] (hG : G.Connected)
    (huv : u ≠ v) (hu : G.degree u = 3) (hv : G.degree v = 3)
    (htwo : ∀ x, x ≠ u → x ≠ v → G.degree x = 2) :
    (AttachedCycles G u v ∧ ¬ ThetaPaths G u v) ∨
      (ThetaPaths G u v ∧ ¬ AttachedCycles G u v) := by
  rcases classify hG huv hu hv htwo with h | h
  · exact Or.inl ⟨h, attachedCycles_not_thetaPaths h⟩
  · exact Or.inr ⟨h, fun h' => attachedCycles_not_thetaPaths h' h⟩

/-- For any cycle based at the first branch, membership of the other branch
determines which of the two configurations occurs. -/
theorem classify_iff_cycle [Fintype V] [DecidableRel G.Adj] (hG : G.Connected)
    (huv : u ≠ v) (hu : G.degree u = 3) (hv : G.degree v = 3)
    (htwo : ∀ x, x ≠ u → x ≠ v → G.degree x = 2)
    {c : G.Walk u u} (hc : c.IsCycle) :
    (AttachedCycles G u v ↔ v ∉ c.support) ∧ (ThetaPaths G u v ↔ v ∈ c.support) := by
  classical
  obtain ⟨hTheta, hAttached⟩ := classify_of_cycle hG huv hu hv htwo hc
  refine ⟨⟨?_, hAttached⟩, ⟨?_, hTheta⟩⟩
  · exact fun h hm => attachedCycles_not_thetaPaths h (hTheta hm)
  · intro h
    by_contra hn
    exact attachedCycles_not_thetaPaths (hAttached hn) h

end MostafaTwoBranches
