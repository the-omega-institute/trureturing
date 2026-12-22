/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Leaves/MostafaSmallGraph
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Orbits/MostafaOrbitUse
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Prove strictness outside the exceptional small degree profiles. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Leaves.MostafaSmallCounts
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Leaves.MostafaSmallArithmetic

open SimpleGraph Finset MostafaPerfectReversal MostafaUnicyclic
open scoped BigOperators

namespace MostafaLeaf

noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Every possible failure in the finite interval has one of the four
degree-multiplicity patterns listed in Residual. -/
theorem residual_of_bicyclic_failure (hG : G.Connected)
    (hm : G.edgeFinset.card = Fintype.card V + 1)
    (hn : 10 ≤ Fintype.card V) (hn' : Fintype.card V ≤ 16)
    (hleaf : ∃ v, G.degree v = 1)
    (hbad : (Fintype.card V - 6) * concordant (fun v => G.degree v)
      (MostafaSpearmanGraph.betweenness G) ≤
      4 * discordant (fun v => G.degree v) (MostafaSpearmanGraph.betweenness G)) :
    Residual (Fintype.card V) (leaves (fun v => G.degree v)).card
      (hubs (fun v => G.degree v)).card (exceptionalHubs (fun v => G.degree v)).card
      (zeroTwos (fun v => G.degree v) (MostafaSpearmanGraph.betweenness G)).card := by
  classical
  obtain ⟨v, hv⟩ := hleaf
  have hL : 1 ≤ (leaves fun w => G.degree w).card :=
    card_pos.mpr ⟨v, (mem_leaves _ _).mpr hv⟩
  obtain ⟨hH, _, hsum, hC, hD⟩ := bicyclic_count_bounds G hG hm
  have hd := degree_pos_of_bicyclic G hG hm
  have hs := score_classes G hG hm.le
  exact residual_of_count_failure hn hn' hL hH (exceptional_hub_count G hd hm)
    (card_le_card (exceptional_hubs_subset fun w => G.degree w))
    (no_exceptional_hub_count G hd hm) hsum hC hD
    (discordant_upper_bound_exceptional (fun w => G.degree w) _ hd hs) hbad

/-- The improved discordance bound settles order sixteen using the native graph scores. -/
theorem strict_bicyclic_with_leaf_sixteen (hG : G.Connected)
    (hm : G.edgeFinset.card = Fintype.card V + 1)
    (hn : Fintype.card V = 16)
    (hleaf : ∃ v, G.degree v = 1) :
    4 * discordant (fun v => G.degree v) (MostafaSpearmanGraph.betweenness G) <
      (Fintype.card V - 6) * concordant (fun v => G.degree v)
        (MostafaSpearmanGraph.betweenness G) := by
  by_contra! h
  have hr := residual_of_bicyclic_failure G hG hm (by omega) (by omega) hleaf h
  simp [hn, Residual] at hr

end
end MostafaLeaf
