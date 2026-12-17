/- GID: D5/S3/Combinatorics/Graph/Betweenness/MostafaMinimumOrder
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/MostafaMinimumOrder
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Determine the attained minimum order in Mostafa's Problem 4 for two degree values. -/

import D5.S3.Combinatorics.Graph.Betweenness.MostafaSmallGraphs
import D5.S3.Combinatorics.Graph.Betweenness.MostafaReversalWitness

open SimpleGraph MostafaPerfectReversal

namespace MostafaMinimumOrder

/-- The minimum order is eight for connected graphs with two degree values and
all three nondegenerate source correlations equal to minus one. -/
theorem minimum_order :
    (∀ {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
      [DecidableRel G.Adj], G.Connected → Reverses G → 8 ≤ Fintype.card V) ∧
    (∃ G : SimpleGraph (Fin 8),
      letI := Classical.decRel G.Adj
      G.Connected ∧ Reverses G) := by
  constructor
  · intro V _ _ G _ hG h
    by_contra! hn
    obtain ⟨x, y, hd, hb⟩ := MostafaSmallGraphs.exists_nondiscordant G hG hn h.1
    exact (not_lt_of_ge hb) (strict_cross_class _ _ h.2.2.1 h.2.2.2.2.2.1 hd)
  · let G := MostafaReversalWitness.graph
    refine ⟨G, MostafaReversalWitness.witness.1, ?_⟩
    have he : Classical.decRel G.Adj = (inferInstance : DecidableRel G.Adj) :=
      Subsingleton.elim _ _
    exact he.symm ▸ MostafaReversalWitness.witness.2.1

end MostafaMinimumOrder
