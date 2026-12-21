/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/TailReduction
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/TailReduction
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Reduce the sharp bicyclic bound to the remaining four-core score tail. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.FinalCore
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.Orbit3Full
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.Orbit5Full
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaOrbitScoresK6
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.FourCorePrefix

open SimpleGraph MostafaSubdivision MostafaLeaf MostafaLeafless
open MostafaPerfectReversal MostafaSpearmanGraph

namespace MostafaFinal

/-- The sharp bound with the remaining strict four-core score condition. -/
theorem mostafa_problem_3_of_tail_scores
    (htail : ScoresOn 4 (MostafaK4Gap.exportedKeys4.drop 600)) :
    ∀ n : ℕ, 10 ≤ n →
      let D := canonicalBarbell n
      let bound := (10 - (n : ℝ)) / ((n : ℝ) - 2)
      let dD := fun v => D.degree v
      let bD := betweenness D
      D.Connected ∧ D.edgeFinset.card = n + 1 ∧
        (∃ u v, MostafaBarbell.TriangleBarbell D u v) ∧
        0 < (concordant dD bD : ℝ) + discordant dD bD ∧
        gamma dD bD = bound ∧
        ∀ (V : Type u) [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj],
          Fintype.card V = n → G.Connected → G.edgeFinset.card = n + 1 →
          let d := fun v => G.degree v
          let b := betweenness G
          0 < (concordant d b : ℝ) + discordant d b ∧
            bound ≤ gamma d b ∧
            (gamma d b = bound ↔ Nonempty (G ≃g D)) ∧
            ((∃ v, G.degree v = 1) → bound < gamma d b) :=
  mostafa_problem_3_of_four_scores Orbit3Full.scores3
    (MostafaFourCore.packed_scores4_of_tail htail) Orbit5Full.scores5
    MostafaOrbitScores.packed_scores6

end MostafaFinal
