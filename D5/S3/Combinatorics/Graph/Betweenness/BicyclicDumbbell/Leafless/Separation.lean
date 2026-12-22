/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Leafless/Separation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Leafless/LeaflessIsomorphism
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Use separating vertices to characterize shortest walks. -/

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

open SimpleGraph
open scoped Sym2

namespace MostafaWedge

variable {V : Type*} {G : SimpleGraph V}

/-- Two subgraphs whose edges cover the graph, with one common vertex. -/
structure Separates (S T : G.Subgraph) (hub : V) : Prop where
  adj_cover : ∀ ⦃a b⦄, G.Adj a b → S.Adj a b ∨ T.Adj a b
  common : ∀ ⦃a⦄, a ∈ S.verts → a ∈ T.verts → a = hub

theorem Separates.swap {S T : G.Subgraph} {hub : V} (h : Separates S T hub) :
    Separates T S hub :=
  ⟨fun {_ _} ha => (h.adj_cover ha).symm, fun {_} ht hs => h.common hs ht⟩

theorem Separates.verts_cover {S T : G.Subgraph} {hub : V} (h : Separates S T hub)
    (hG : G.Connected) (hh : hub ∈ S.verts) (v : V) : v ∈ S.verts ∨ v ∈ T.verts := by
  obtain ⟨p⟩ := hG.preconnected v hub
  cases p with
  | nil => exact Or.inl hh
  | cons hadj _ =>
    exact (h.adj_cover hadj).imp Subgraph.Adj.fst_mem Subgraph.Adj.fst_mem

theorem Separates.walk_le_of_avoids {S T : G.Subgraph} {hub a b : V} (h : Separates S T hub)
    (w : G.Walk a b) (ha : a ∈ S.verts) (havoid : hub ∉ w.support) : w.toSubgraph ≤ S := by
  induction w with
  | nil => exact (singletonSubgraph_le_iff _ _).2 ha
  | @cons u v _ hadj w ih =>
    have hs : S.Adj u v := by
      rcases h.adj_cover hadj with hs | ht
      · exact hs
      · exact (havoid (h.common ha ht.fst_mem ▸ (Walk.cons hadj w).start_mem_support)).elim
    exact sup_le ((subgraphOfAdj_le_iff _ _).2 hs)
      (ih hs.snd_mem fun hm => havoid (by simp [hm]))

theorem Separates.path_le {S T : G.Subgraph} {hub a b : V} (h : Separates S T hub)
    (w : G.Walk a b) (hp : w.IsPath) (ha : a ∈ S.verts) (hb : b ∈ S.verts) :
    w.toSubgraph ≤ S := by
  induction w with
  | nil => exact (singletonSubgraph_le_iff _ _).2 ha
  | cons hadj w ih =>
    obtain ⟨hp', hnot⟩ := (Walk.cons_isPath_iff _ _).mp hp
    rcases h.adj_cover hadj with hs | ht
    · exact sup_le ((subgraphOfAdj_le_iff _ _).2 hs) (ih hp' hs.snd_mem hb)
    · have he := h.common ha ht.fst_mem
      have hn : hub ∉ w.support := he ▸ hnot
      have hle := h.swap.walk_le_of_avoids w ht.snd_mem hn
      have he' := h.common hb (hle.left w.end_mem_verts_toSubgraph)
      exact (hn (he' ▸ w.end_mem_support)).elim

theorem Separates.hub_mem_cross {S T : G.Subgraph} {hub a b : V} (h : Separates S T hub)
    (w : G.Walk a b) (ha : a ∈ S.verts) (hb : b ∈ T.verts) (hbh : b ≠ hub) :
    hub ∈ w.support := by
  by_contra hn
  have hle := h.walk_le_of_avoids w ha hn
  exact hbh (h.common (hle.left w.end_mem_verts_toSubgraph) hb)

theorem separates_cycles {hub : V} (p q : G.Walk hub hub)
    (hinter : ∀ x, x ∈ p.support → x ∈ q.support → x = hub)
    (hcover : p.edgeSet ∪ q.edgeSet = G.edgeSet) :
    Separates p.toSubgraph q.toSubgraph hub := by
  refine ⟨?_, fun {_} ha hb => hinter _ (p.mem_verts_toSubgraph.mp ha) (q.mem_verts_toSubgraph.mp hb)⟩
  intro a b hab
  have hm := G.mem_edgeSet.mpr hab
  rw [← hcover, ← p.edgeSet_toSubgraph, ← q.edgeSet_toSubgraph] at hm
  exact hm.imp p.toSubgraph.mem_edgeSet.mp q.toSubgraph.mem_edgeSet.mp

end MostafaWedge
