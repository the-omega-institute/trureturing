/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Leafless/TriangleEar
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Leafless/LeaflessIsomorphism
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Bound scores in the presence of a short theta branch. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Leafless.ThetaGeometry
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Leafless.Scores
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Leafless.Cycle

open SimpleGraph Finset MostafaGeometry MostafaWedge
open scoped BigOperators Sym2

namespace MostafaTheta

variable {V : Type*} {G : SimpleGraph V}

private theorem geodesic_avoids_of_adj_neighbors {a b z : V} {p : G.Walk a b}
    (hp : p.length = G.dist a b) (ha : a ≠ z) (hb : b ≠ z)
    (hclique : ∀ l r, G.Adj z l → G.Adj z r → l ≠ r → G.Adj l r) :
    z ∉ p.support := by
  intro hz
  obtain ⟨i, hi, hil⟩ := Walk.mem_support_iff_exists_getVert.mp hz
  have hpos : 0 < i := by
    by_contra! h
    exact ha (by simpa [show i = 0 by omega] using hi)
  have hlt : i < p.length := by
    apply lt_of_le_of_ne hil
    intro h
    exact hb (by simpa [h] using hi)
  let j := i - 1
  have hj : j + 1 = i := by dsimp [j]; omega
  have hjl : j + 2 ≤ p.length := by omega
  have hL := p.adj_getVert_succ (i := j) (by omega)
  have hR := p.adj_getVert_succ (i := i) hlt
  rw [hj, hi] at hL
  rw [hi, ← hj] at hR
  have hne : p.getVert j ≠ p.getVert (j + 2) := by
    intro h
    have := (p.isPath_of_length_eq_dist hp).getVert_injOn
      (show j ≤ p.length by omega) hjl h
    omega
  have hshort : G.dist (p.getVert j) (p.getVert (j + 2)) = 1 :=
    dist_eq_one_iff_adj.mpr (hclique _ _ hL.symm hR hne)
  have hseg := length_eq_dist_of_subwalk hp
    (((p.drop j).isSubwalk_take 2).trans (p.isSubwalk_drop j))
  rw [Walk.take_length, Walk.drop_length, Nat.min_eq_left (by omega : 2 ≤ p.length - j),
    Walk.drop_getVert, hshort] at hseg
  omega

private theorem dist_to_first_of_triangle_ear {z u v w : V}
    (hne : z ≠ w) (huw : G.Adj u w) (hzu : G.Adj z u) (hwv : w ≠ v)
    (hnb : ∀ x, G.Adj z x → x = u ∨ x = v) :
    G.dist z w = 2 := by
  let p := Walk.cons hzu (Walk.cons huw Walk.nil)
  have hza : ¬ G.Adj z w := by
    intro h
    rcases hnb _ h with h | h
    · exact huw.ne h.symm
    · exact hwv h
  have hlo := p.reachable.one_lt_dist_of_ne_of_not_adj hne hza
  have hhi := G.dist_le p
  change G.dist z w ≤ 2 at hhi
  omega

private theorem first_of_geodesic_through_ear_neighbor {z u v w t : V}
    (hvw : ¬ G.Adj v w)
    (hnb : ∀ x, G.Adj z x → x = u ∨ x = v) (hd : G.dist z w = 2)
    {p : G.Walk z t} (hp : p.length = G.dist z t) (hw : w ∈ p.support) :
    p.snd = u ∧ 2 ≤ p.length := by
  obtain ⟨i, hi, hil⟩ := Walk.mem_support_iff_exists_getVert.mp hw
  have htake := length_eq_dist_of_subwalk hp (p.isSubwalk_take i)
  rw [Walk.take_length, Nat.min_eq_left hil, hi, hd] at htake
  subst i
  have ha : G.Adj z p.snd := p.adj_snd (Walk.not_nil_iff_lt_length.mpr (by omega))
  have hadj := p.adj_getVert_succ (i := 1) (by omega)
  rw [hi] at hadj
  have hu : p.snd = u := (hnb _ ha).resolve_right fun h => hvw (h ▸ hadj)
  exact ⟨hu, hil⟩

variable [Fintype V] [DecidableRel G.Adj]

private theorem weight_le_at_triangle_ear {z u v w t : V}
    (hzu : G.Adj z u) (huw : G.Adj u w)
    (hvw : ¬ G.Adj v w) (hwv : w ≠ v) (hzw : z ≠ w)
    (hnb : ∀ x, G.Adj z x → x = u ∨ x = v) :
    weight G w s(z, t) ≤ weight G u s(z, t) := by
  classical
  have hd := dist_to_first_of_triangle_ear (v := v) hzw huw hzu hwv hnb
  by_cases htw : t = w
  · subst t
    simpa [weight_mk, endpointWeight] using weight_nonneg (G := G) u s(z, w)
  by_cases htu : t = u
  · subst t
    have hzero := weight_eq_zero_of_avoids (G := G) (v := w) (a := z) (b := u) (by
      intro p hp hw
      have hlen := mem_geodesics.mp hp
      have := (first_of_geodesic_through_ear_neighbor hvw hnb hd hlen hw).2
      rw [dist_eq_one_iff_adj.mpr hzu] at hlen
      omega)
    rw [hzero]
    exact weight_nonneg (G := G) u _
  rw [weight_mk, weight_mk, endpointWeight, endpointWeight,
    ite_eq_right (not_or.mpr ⟨hzw, htw⟩), ite_eq_right (not_or.mpr ⟨hzu.ne, htu⟩)]
  unfold pathFraction throughCount
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro p hp
  obtain ⟨hg, hw⟩ := mem_filter.mp hp
  have hu := (first_of_geodesic_through_ear_neighbor hvw hnb hd
    (mem_geodesics.mp hg) hw).1
  exact mem_filter.mpr ⟨hg, hu ▸ p.getVert_mem_support 1⟩

private theorem weight_lt_at_triangle_ear {z u v w : V}
    (hzu : G.Adj z u) (huw : G.Adj u w)
    (hwv : w ≠ v) (hzw : z ≠ w)
    (hnb : ∀ x, G.Adj z x → x = u ∨ x = v) :
    weight G w s(z, w) < weight G u s(z, w) := by
  classical
  let p := Walk.cons hzu (Walk.cons huw Walk.nil)
  have hd := dist_to_first_of_triangle_ear (v := v) hzw huw hzu hwv hnb
  have hgeo : p ∈ geodesics G z w := mem_geodesics.mpr (by
    change 2 = G.dist z w
    exact hd.symm)
  rw [weight_mk, weight_mk, endpointWeight, endpointWeight,
    ite_eq_left (Or.inr rfl), ite_eq_right (not_or.mpr ⟨hzu.ne, huw.ne.symm⟩)]
  unfold pathFraction throughCount
  exact div_pos (Nat.cast_pos.mpr (card_pos.mpr ⟨p, mem_filter.mpr ⟨hgeo, by simp [p]⟩⟩))
    (Nat.cast_pos.mpr (card_pos.mpr ⟨p, hgeo⟩))

/-- Attaching a triangular ear to a cycle raises the ambient score at a branch
above that of the next vertex along the cycle away from the shared edge. -/
theorem betweenness_lt_of_cycle_triangle_ear {u v w z : V}
    (c : G.Walk u u) (hc : c.IsCycle) (hw : w ∈ c.support)
    (hverts : ∀ x, x ∈ c.support ↔ x ≠ z)
    (hedges : ∀ x y, x ≠ z → y ≠ z → G.Adj x y → s(x, y) ∈ c.edges)
    (hzu : G.Adj z u) (huv : G.Adj u v) (huw : G.Adj u w)
    (hvw : ¬ G.Adj v w) (hwv : w ≠ v)
    (hnb : ∀ x, G.Adj z x → x = u ∨ x = v) :
    MostafaSpearmanGraph.betweenness G w < MostafaSpearmanGraph.betweenness G u := by
  classical
  let S := c.toSubgraph
  let x : S.verts := ⟨u, c.mem_verts_toSubgraph.mpr c.start_mem_support⟩
  let y : S.verts := ⟨w, c.mem_verts_toSubgraph.mpr hw⟩
  have hcS : S.coe.Preconnected := c.toSubgraph_connected.preconnected
  have hstay (a b : S.verts) (p : G.Walk a.val b.val) (hp : p ∈ geodesics G a.val b.val) :
      p.toSubgraph ≤ S := by
    have ha : a.val ≠ z := (hverts _).mp (c.mem_verts_toSubgraph.mp a.property)
    have hb : b.val ≠ z := (hverts _).mp (c.mem_verts_toSubgraph.mp b.property)
    have hz := geodesic_avoids_of_adj_neighbors (mem_geodesics.mp hp) ha hb (z := z) (by
      intro l r hl hr hne
      rcases hnb _ hl with rfl | rfl <;> rcases hnb _ hr with rfl | rfl
      · exact (hne rfl).elim
      · exact huv
      · exact huv.symm
      · exact (hne rfl).elim)
    by_cases hn : p.Nil
    · have hab : a = b := Subtype.ext hn.eq
      subst b
      rw [hn.eq_nil]
      simp [Walk.toSubgraph, a.property]
    · apply (p.toSubgraph_le_iff hn).mpr
      intro e he
      induction e using Sym2.ind with
      | _ l r =>
        rw [Walk.edgeSet_toSubgraph]
        exact hedges l r (fun h => hz (h ▸ p.fst_mem_support_of_mem_edges he))
          (fun h => hz (h ▸ p.snd_mem_support_of_mem_edges he)) (p.adj_of_mem_edges he)
  obtain ⟨e, he⟩ := cycle_subgraph_iso_transitive hc x y
  have hbase := native_iso e x
  rw [he, native_subgraph_contribution S x hcS hstay,
    native_subgraph_contribution S y hcS hstay] at hbase
  let I := pairsWithin S.verts
  let A := pairsWithin (Set.univ : Set V)
  have hI : I ⊆ A := by
    intro e he
    induction e using Sym2.ind with
    | _ a b => exact mem_pairsWithin.mpr ⟨(mem_pairsWithin.mp he).1, trivial, trivial⟩
  have hout : (∑ e ∈ A \ I, weight G w e) < ∑ e ∈ A \ I, weight G u e := by
    have hzw : z ≠ w := ((hverts w).mp hw).symm
    apply sum_lt_sum
    · intro p hp
      obtain ⟨hall, hnot⟩ := mem_sdiff.mp hp
      induction p using Sym2.ind with
      | _ a b =>
        have hab := (mem_pairsWithin.mp hall).1
        have hz : a = z ∨ b = z := by
          by_contra! hn
          exact hnot (mem_pairsWithin.mpr ⟨hab, c.mem_verts_toSubgraph.mpr ((hverts _).mpr hn.1),
            c.mem_verts_toSubgraph.mpr ((hverts _).mpr hn.2)⟩)
        rcases hz with rfl | rfl
        · exact weight_le_at_triangle_ear hzu huw hvw hwv hzw hnb
        · rw [Sym2.eq_swap]
          exact weight_le_at_triangle_ear hzu huw hvw hwv hzw hnb
    · refine ⟨s(z, w), mem_sdiff.mpr ⟨?_, ?_⟩,
        weight_lt_at_triangle_ear hzu huw hwv hzw hnb⟩
      · exact mem_pairsWithin.mpr ⟨hzw, trivial, trivial⟩
      · intro h
        exact (hverts z).mp (c.mem_verts_toSubgraph.mp (mem_pairsWithin.mp h).2.1) rfl
  have hu := sum_sdiff hI (f := weight G u)
  have hwl := sum_sdiff hI (f := weight G w)
  change (∑ e ∈ I, weight G u e) = (∑ e ∈ I, weight G w e) at hbase
  rw [native_eq_sum_weight, native_eq_sum_weight]
  change (∑ e ∈ A, weight G w e) < ∑ e ∈ A, weight G u e
  linarith

end MostafaTheta
