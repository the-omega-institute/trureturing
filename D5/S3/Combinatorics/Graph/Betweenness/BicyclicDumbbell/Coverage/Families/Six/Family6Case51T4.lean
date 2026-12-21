/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Families/Six/Family6Case51T4
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/ScoreTransfer
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Check packed representatives over a fixed subdivision budget. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Families.Six.Family6Case51Data
open MostafaLeaf
namespace MostafaLeaf
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option linter.unusedTactic false
theorem f6_51Check4_0 :
    checkPackedMoves f6_51Endpoints (packedInputs f6_51Shape 4 0)
      f6_51Perms (f6_51Witness 4 0) f6_51Tree = true := by
  decide +kernel

theorem f6_51Check4_1 :
    checkPackedMoves f6_51Endpoints (packedInputs f6_51Shape 4 1)
      f6_51Perms (f6_51Witness 4 1) f6_51Tree = true := by
  decide +kernel

theorem f6_51Check4_2 :
    checkPackedMoves f6_51Endpoints (packedInputs f6_51Shape 4 2)
      f6_51Perms (f6_51Witness 4 2) f6_51Tree = true := by
  decide +kernel

theorem f6_51Check4_3 :
    checkPackedMoves f6_51Endpoints (packedInputs f6_51Shape 4 3)
      f6_51Perms (f6_51Witness 4 3) f6_51Tree = true := by
  decide +kernel

theorem f6_51Check4_4 :
    checkPackedMoves f6_51Endpoints (packedInputs f6_51Shape 4 4)
      f6_51Perms (f6_51Witness 4 4) f6_51Tree = true := by
  decide +kernel

theorem f6_51Checks4 (first : ℕ) (hf : first ≤ 4) :
    checkPackedMoves f6_51Endpoints (packedInputs f6_51Shape 4 first)
      f6_51Perms (f6_51Witness 4 first) f6_51Tree = true := by
  interval_cases first
  · exact f6_51Check4_0
  · exact f6_51Check4_1
  · exact f6_51Check4_2
  · exact f6_51Check4_3
  · exact f6_51Check4_4

end MostafaLeaf
