/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Leafless/Cycle
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Leafless/LeaflessIsomorphism
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Establish distance and walk properties of circulant cycles. -/

import Mathlib.Combinatorics.SimpleGraph.Circulant
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

open SimpleGraph

namespace MostafaWedge

variable {V : Type*} {G : SimpleGraph V}

private theorem cycleGraph_degree {n : ℕ} (hn : 3 ≤ n) (a : Fin n) :
    (cycleGraph n).degree a = 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  exact cycleGraph_degree_three_le

theorem cycle_subgraph_iso {hub : V} {p : G.Walk hub hub} (hp : p.IsCycle)
    [Fintype p.toSubgraph.verts] :
    Nonempty (cycleGraph p.length ≃g p.toSubgraph.coe) := by
  classical
  let S := p.toSubgraph
  have hlen : p.tail.support.length = p.length := by
    rw [Walk.length_support, p.length_tail_add_one hp.not_nil]
  have hverts (v : V) : v ∈ p.tail.support ↔ v ∈ S.verts := by
    rw [p.mem_verts_toSubgraph, ← p.cons_support_tail hp.not_nil, List.mem_cons]
    exact ⟨Or.inr, fun h => h.elim (fun he => he ▸ p.tail.end_mem_support) id⟩
  have hcard : Fintype.card S.verts = p.length := by
    rw [Fintype.card_of_subtype p.tail.support.toFinset (fun v => by simpa using hverts v),
      List.toFinset_card_of_nodup hp.isPath_tail.support_nodup, hlen]
  have hcycle : p.mapToSubgraph.IsCycle :=
    Walk.IsCycle.of_map (p.map_mapToSubgraph_hom.symm ▸ hp)
  have hcopy : cycleGraph p.length ⊑ S.coe := by
    apply (cycleGraph_isContained_iff (by have := hp.three_le_length; omega)).2
    refine ⟨_, p.mapToSubgraph, hcycle, ?_⟩
    exact (Walk.length_map S.hom p.mapToSubgraph).symm.trans
      (congrArg Walk.length p.map_mapToSubgraph_hom)
  obtain ⟨f⟩ := hcopy
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).2 ⟨f.injective, by simp [hcard]⟩
  refine ⟨{ toEquiv := Equiv.ofBijective f hbij, map_rel_iff' := ?_ }⟩
  intro a b
  change S.coe.Adj (f a) (f b) ↔ (cycleGraph p.length).Adj a b
  refine ⟨?_, f.toHom.map_adj⟩
  intro hab
  have hsdeg : S.coe.degree (f a) = 2 := by
    rw [Subgraph.coe_degree, Subgraph.degree, ← Nat.card_eq_fintype_card]
    exact hp.ncard_neighborSet_toSubgraph_eq_two (p.mem_verts_toSubgraph.mp (f a).property)
  have hcdeg := cycleGraph_degree hp.three_le_length a
  have hsurj : Function.Surjective (f.mapNeighborSet a) := by
    apply ((Fintype.bijective_iff_injective_and_card (f.mapNeighborSet a)).2
      ⟨(f.mapNeighborSet a).injective, ?_⟩).2
    rw [card_neighborSet_eq_degree, card_neighborSet_eq_degree, hcdeg, hsdeg]
  obtain ⟨y, hy⟩ := hsurj ⟨f b, hab⟩
  have he : y.val = b := f.injective (congrArg Subtype.val hy)
  exact he ▸ y.property

theorem cycleGraph_iso_transitive {n : ℕ} (hn : 3 ≤ n) (a b : Fin n) :
    ∃ e : cycleGraph n ≃g cycleGraph n, e a = b := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  let e : cycleGraph (k + 3) ≃g cycleGraph (k + 3) :=
    { toEquiv := Equiv.addRight (b - a)
      map_rel_iff' := by
        intro x y
        change (cycleGraph (k + 3)).Adj (x + (b - a)) (y + (b - a)) ↔ _
        simp only [cycleGraph_adj, add_sub_add_right_eq_sub] }
  exact ⟨e, (add_comm a (b - a)).trans (sub_add_cancel b a)⟩

theorem cycle_subgraph_iso_transitive {hub : V} {p : G.Walk hub hub} (hp : p.IsCycle)
    [Fintype p.toSubgraph.verts] (a b : p.toSubgraph.verts) :
    ∃ e : p.toSubgraph.coe ≃g p.toSubgraph.coe, e a = b := by
  obtain ⟨i⟩ := cycle_subgraph_iso hp
  obtain ⟨e, he⟩ := cycleGraph_iso_transitive hp.three_le_length (i.symm a) (i.symm b)
  exact ⟨(i.symm.trans e).trans i, by simp [he]⟩

end MostafaWedge
