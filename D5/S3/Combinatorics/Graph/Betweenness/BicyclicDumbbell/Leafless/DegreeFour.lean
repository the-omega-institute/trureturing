/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Leafless/DegreeFour
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Leafless/LeaflessIsomorphism
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Prove the gamma inequality for the degree-four case. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Leafless.MostafaStrict
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Leafless.Counts

open SimpleGraph MostafaSpearmanGraph MostafaPerfectReversal

namespace MostafaWedge

variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]

/-- The one-degree-four branch of the leafless bicyclic classification. -/
theorem degree_four_goodman_kruskal [LinearOrder V] (hG : G.Connected)
    (hm : G.edgeFinset.card = Fintype.card V + 1) {hub : V}
    (hfour : G.degree hub = 4) (htwo : ∀ x, x ≠ hub → G.degree x = 2) :
    let d := fun x => G.degree x
    let b := betweenness G
    (∀ x, x ≠ hub → b x < b hub) ∧
      discordant d b = 0 ∧ concordant d b = Fintype.card V - 1 ∧ gamma d b = 1 := by
  dsimp only
  have hs := degree_four_betweenness_strict hG hm hfour htwo
  obtain ⟨hd, hc⟩ := counts_of_strict_hub (fun x => G.degree x) (betweenness G) hub
    (by decide : 2 < 4) hfour htwo hs
  refine ⟨hs, hd, hc, ?_⟩
  have hn := G.degree_lt_card_verts hub
  have hpos : (0 : ℝ) < ((Fintype.card V - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < Fintype.card V - 1 by omega)
  unfold gamma
  rw [hd, hc, Nat.cast_zero, sub_zero, add_zero, div_self hpos.ne']

end MostafaWedge
