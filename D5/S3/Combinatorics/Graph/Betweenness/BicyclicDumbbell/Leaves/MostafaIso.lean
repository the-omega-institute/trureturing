/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Leaves/MostafaIso
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Leaves/MostafaLeafGraph
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Transport native concordance and discordance under graph isomorphisms. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Leaves.MostafaSmallGraph
import D5.S3.Combinatorics.Graph.Betweenness.MostafaSmallGraphs

open SimpleGraph Finset MostafaPerfectReversal

namespace MostafaLeaf

open private iso_score from D5.S3.Combinatorics.Graph.Betweenness.MostafaSmallGraphs
open private concordant_degree_ordered from D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Leaves.MostafaLeafPairs

noncomputable section

variable {V W : Type*} [Fintype V] [Fintype W] [LinearOrder V] [LinearOrder W]
  {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]

private theorem degree_ordered_count_iso (e : G ≃g H) (hG : G.Connected)
    (r : ℚ → ℚ → Prop) [DecidableRel r] :
    (univ.filter fun p : V × V => G.degree p.1 < G.degree p.2 ∧
      r (MostafaSpearmanGraph.betweenness G p.1) (MostafaSpearmanGraph.betweenness G p.2)).card =
    (univ.filter fun p : W × W => H.degree p.1 < H.degree p.2 ∧
      r (MostafaSpearmanGraph.betweenness H p.1) (MostafaSpearmanGraph.betweenness H p.2)).card := by
  apply Finset.card_bij' (fun p _ => (e p.1, e p.2)) (fun p _ => (e.symm p.1, e.symm p.2))
  · intro p hp
    simpa only [mem_filter, mem_univ, true_and, ← e.degree_eq, ← iso_score e hG] using hp
  · intro p hp
    have hH := hG.map e.toHom e.surjective
    simpa only [mem_filter, mem_univ, true_and, ← e.symm.degree_eq, ← iso_score e.symm hH] using hp
  · intro p _
    simp
  · intro p _
    simp

/-- Both native counts are independent of the labelling of graph vertices. -/
theorem counts_iso (e : G ≃g H) (hG : G.Connected) :
    concordant (fun v => G.degree v) (MostafaSpearmanGraph.betweenness G) =
      concordant (fun v => H.degree v) (MostafaSpearmanGraph.betweenness H) ∧
    discordant (fun v => G.degree v) (MostafaSpearmanGraph.betweenness G) =
      discordant (fun v => H.degree v) (MostafaSpearmanGraph.betweenness H) := by
  constructor
  · rw [concordant_degree_ordered, concordant_degree_ordered]
    exact degree_ordered_count_iso e hG (· < ·)
  · rw [discordant_degree_ordered, discordant_degree_ordered]
    exact degree_ordered_count_iso e hG (· > ·)

end
end MostafaLeaf
