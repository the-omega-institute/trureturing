/- GID: D5/S3/Combinatorics/Graph/Betweenness/MostafaSpearman
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/MostafaSpearman
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Metric]
   utility: none
   digest: Proves Spearman positivity on the two classes of Mostafa's Open Problem 1. -/

import D5.S3.Combinatorics.Graph.Betweenness.MostafaFiniteRank
import D5.S3.Combinatorics.Graph.Betweenness.MostafaSpearmanGraph

namespace MostafaSpearman

open MostafaFiniteRank

/-- Mostafa's Problem 1. Degree and unnormalized geodesic betweenness have
positive centered midrank sums of squares and strictly positive Spearman correlation. -/
theorem spearman_pos {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hG : G.Connected) :
    letI : DecidableRel G.Adj := Classical.decRel G.Adj
    ((G.IsTree ∧ 3 ≤ Fintype.card V) ∨
      (4 ≤ Fintype.card V ∧ Nat.card G.edgeSet = Fintype.card V ∧
        ∃ u v, G.degree u ≠ G.degree v)) →
    0 < rankDot (fun v => G.degree v) (fun v => G.degree v) ∧
      0 < rankDot (MostafaSpearmanGraph.betweenness G) (MostafaSpearmanGraph.betweenness G) ∧
      0 < spearman (fun v => G.degree v) (MostafaSpearmanGraph.betweenness G) := by
  let : DecidableRel G.Adj := Classical.decRel G.Adj
  intro hclass
  have graph := MostafaSpearmanGraph.source_graph_hypotheses G hG hclass
  have exists_pos : ∃ v, 0 < MostafaSpearmanGraph.betweenness G v := by
    by_contra! h
    have hz : MostafaSpearmanGraph.zeroVertices G = Finset.univ := by
      ext v
      simp [le_antisymm (h v) (graph.scores.nonnegative v)]
    have hlt := graph.zero_count_lt_order
    rw [hz, Finset.card_univ] at hlt
    exact lt_irrefl _ hlt
  have ranks : RankHypotheses (fun v => G.degree v) (MostafaSpearmanGraph.betweenness G) := {
    degree_pos := graph.degree_pos
    leaves_pos := by
      simpa only [leafCount, MostafaUnicyclic.leaves] using graph.leaf_count_pos
    hubs_le_leaves := by
      simpa only [hubCount, leafCount, MostafaUnicyclic.hubs, MostafaUnicyclic.leaves]
        using graph.hub_count_le_leaf_count
    score_nonneg := graph.scores.nonnegative
    leaf_score_zero := graph.scores.leaf_zero
    hub_score_pos := graph.scores.hub_positive
    exists_score_pos := exists_pos }
  obtain ⟨hd, hb, _, hρ⟩ :=
    MostafaFiniteRank.spearman_pos (fun v => G.degree v) (MostafaSpearmanGraph.betweenness G) ranks
  exact ⟨hd, hb, hρ⟩

end MostafaSpearman
