/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Families/Four/Family4Case2T11
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/ScoreTransfer
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Replay packed move checks over a fixed subdivision budget. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Families.Four.Family4Case2Data
open MostafaLeaf
namespace MostafaLeaf
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option linter.unusedTactic false
macro "replayMostafaF4Case2T11" : term =>
  `(show ∀ (first : ℕ), first ≤ 11 →
    checkPackedMoves f4_2Endpoints (packedInputs f4_2Shape 11 first)
      f4_2Perms (f4_2Witness 11 first) f4_2Tree = true from fun first hf => by
      interval_cases first
      · exact Eq.refl true
      · exact Eq.refl true
      · exact Eq.refl true
      · exact Eq.refl true
      · exact Eq.refl true
      · exact Eq.refl true
      · exact Eq.refl true
      · exact Eq.refl true
      · exact Eq.refl true
      · exact Eq.refl true
      · exact Eq.refl true
      · exact Eq.refl true
  )

end MostafaLeaf
