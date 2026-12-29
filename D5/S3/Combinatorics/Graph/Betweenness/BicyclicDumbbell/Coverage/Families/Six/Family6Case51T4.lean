/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Families/Six/Family6Case51T4
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/ScoreTransfer
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Replay packed move checks over a fixed subdivision budget. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Families.Six.Family6Case51Data
open MostafaLeaf
namespace MostafaLeaf
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option linter.unusedTactic false
macro "replayMostafaF6Case51T4" : term =>
  `(show ∀ (first : ℕ), first ≤ 4 →
    checkPackedMoves f6_51Endpoints (packedInputs f6_51Shape 4 first)
      f6_51Perms (f6_51Witness 4 first) f6_51Tree = true from fun first hf => by
      interval_cases first
      · exact Eq.refl true
      · exact Eq.refl true
      · exact Eq.refl true
      · exact Eq.refl true
      · exact Eq.refl true
  )

end MostafaLeaf
