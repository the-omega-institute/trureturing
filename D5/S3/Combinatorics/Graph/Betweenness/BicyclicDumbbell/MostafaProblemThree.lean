/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Prove the sharp bicyclic Goodman–Kruskal gamma bound and characterize equality. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.FinalCore
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.Orbit3Full
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.Orbit5Full
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaOrbitScoresK6
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.FourCorePrefix
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.Orbit4Completion600To1815

open SimpleGraph MostafaLeaf MostafaSubdivision MostafaLeafless
open MostafaPerfectReversal MostafaSpearmanGraph

namespace MostafaFinal

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
/-- Mostafa Problem 3, with the sharp bound attained by the canonical triangle dumbbell. -/
theorem mostafa_problem_3 :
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
  mostafa_problem_3_of_four_scores mostafaThreeCoreScores
    (mostafaFourCoreOrderedScores mostafaFourCoreTailScores) mostafaFiveCoreScores
    mostafaSixCoreOrderedScores

end MostafaFinal
