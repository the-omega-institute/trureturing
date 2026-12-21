/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Leafless/ThetaTraffic
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Leafless/LeaflessIsomorphism
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Express theta graph scores as edge traffic sums. -/

import D5.S3.Combinatorics.Graph.Betweenness.MostafaEdgeTraffic

open SimpleGraph Finset MostafaGeometry
open scoped BigOperators Sym2

open private firstEdgeTraffic firstEdgeFraction firstEdgeTraffic_eq_sum_univ edgeFraction
  edgeFraction_le_pathFraction edgeBetweenness unorderedPairs unorderedVertexFraction
  unorderedEdgeFraction edgeBetweenness_eq_sum_away_add_firstEdgeTraffic
  edgeBetweenness_eq_betweenness_add_firstEdgeTraffic_of_degree_two
  firstEdgeTraffic_sub_le_betweenness_sub_of_degree_two
  chainForwardTraffic chainForwardTraffic_monotoneOn_of_bypass
  from D5.S3.Combinatorics.Graph.Betweenness.MostafaEdgeTraffic

namespace MostafaTheta

noncomputable section

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The published native first-edge traffic, with a public name. -/
abbrev traffic := firstEdgeTraffic G

private theorem edgeFraction_lt_pathFraction {x y s t : V} {p : G.Walk s t}
    (hp : (by classical exact p ∈ geodesics G s t)) (hx : x ∈ p.support) (he : s(x, y) ∉ p.edges) :
    letI := Classical.decEq V
    edgeFraction G s(x, y) s t < pathFraction G x s t := by
  classical
  unfold edgeFraction pathFraction throughCount
  dsimp only
  apply div_lt_div_of_pos_right _ (by exact_mod_cast card_pos.mpr ⟨p, hp⟩)
  apply Nat.cast_lt.mpr
  apply card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨?_, ?_⟩
  · intro q hq
    obtain ⟨hg, hed⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨hg, q.fst_mem_support_of_mem_edges hed⟩
  · intro heq
    have hm : p ∈ (geodesics G s t).filter (fun q => x ∈ q.support) := mem_filter.mpr ⟨hp, hx⟩
    rw [← heq] at hm
    exact he (mem_filter.mp hm).2

/-- An internal geodesic witness bypassing the edge makes the score comparison strict,
even when the opposing first-edge traffic values are equal. -/
theorem betweenness_lt_of_traffic_le_of_internal_geodesic {x y s t : V}
    (hxy : G.Adj x y) (hy : G.degree y = 2) (hT : traffic G x y ≤ traffic G y x)
    (hs : s ≠ x) (ht : t ≠ x) (hst : s ≠ t)
    {p : G.Walk s t} (hp : (by classical exact p ∈ geodesics G s t)) (hx : x ∈ p.support)
    (he : s(x, y) ∉ p.edges) :
    MostafaSpearmanGraph.betweenness G y < MostafaSpearmanGraph.betweenness G x := by
  classical
  have hsum : (∑ e ∈ unorderedPairs (univ.erase x), unorderedEdgeFraction G s(x, y) e) <
      ∑ e ∈ unorderedPairs (univ.erase x), unorderedVertexFraction G x e := by
    apply sum_lt_sum
    · intro e _
      induction e using Sym2.ind with
      | _ a b => exact edgeFraction_le_pathFraction G x y a b
    · refine ⟨s(s, t), ?_, edgeFraction_lt_pathFraction G hp hx he⟩
      simp [unorderedPairs, hs, ht, hst]
  have hE := edgeBetweenness_eq_sum_away_add_firstEdgeTraffic G x y
  have hY := edgeBetweenness_eq_betweenness_add_firstEdgeTraffic_of_degree_two G hxy.symm hy
  rw [Sym2.eq_swap (a := y) (b := x), hE] at hY
  change _ < ∑ e ∈ unorderedPairs (univ.erase x), unorderedVertexFraction G x e
  change firstEdgeTraffic G x y ≤ firstEdgeTraffic G y x at hT
  linarith

theorem betweenness_le_of_traffic_le_of_degree_two {x y : V}
    (hxy : G.Adj x y) (hy : G.degree y = 2) (hT : traffic G x y ≤ traffic G y x) :
    MostafaSpearmanGraph.betweenness G y ≤ MostafaSpearmanGraph.betweenness G x := by
  have h := firstEdgeTraffic_sub_le_betweenness_sub_of_degree_two G hxy hy
  change firstEdgeTraffic G x y ≤ firstEdgeTraffic G y x at hT
  linarith

/-- Two nonadjacent other neighbors supply the required internal geodesic. -/
theorem betweenness_lt_of_traffic_le_of_nonadjacent_neighbors {x y s t : V}
    (hxy : G.Adj x y) (hy : G.degree y = 2) (hT : traffic G x y ≤ traffic G y x)
    (hs : G.Adj x s) (ht : G.Adj x t) (hsy : s ≠ y) (hty : t ≠ y)
    (hst : s ≠ t) (hn : ¬ G.Adj s t) :
    MostafaSpearmanGraph.betweenness G y < MostafaSpearmanGraph.betweenness G x := by
  classical
  let p := Walk.cons hs.symm (Walk.cons ht Walk.nil)
  refine betweenness_lt_of_traffic_le_of_internal_geodesic G hxy hy hT
    hs.ne.symm ht.ne.symm hst (p := p) ?_ ?_ ?_
  · apply mem_geodesics.mpr
    have hle := G.dist_le p
    have hpos : G.dist s t ≠ 0 := by
      intro h
      exact hst (p.reachable.dist_eq_zero_iff.mp h)
    have hone : G.dist s t ≠ 1 := fun h => hn (dist_eq_one_iff_adj.mp h)
    change 2 = G.dist s t
    change G.dist s t ≤ 2 at hle
    omega
  · simp [p]
  · simp [p, hs.ne, ht.ne, Ne.symm hsy, Ne.symm hty]

end
end MostafaTheta
