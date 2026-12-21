/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Families/Six/Family6Case49T4
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/ScoreTransfer
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Check packed representatives over a fixed subdivision budget. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Families.Six.Family6Case49Data
open MostafaLeaf
namespace MostafaLeaf
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option linter.unusedTactic false
theorem f6_49Check4_0 :
    checkPackedMoves f6_49Endpoints (packedInputs f6_49Shape 4 0)
      f6_49Perms (f6_49Witness 4 0) f6_49Tree = true := by
  decide +kernel

theorem f6_49Check4_1 :
    checkPackedMoves f6_49Endpoints (packedInputs f6_49Shape 4 1)
      f6_49Perms (f6_49Witness 4 1) f6_49Tree = true := by
  decide +kernel

theorem f6_49Check4_2 :
    checkPackedMoves f6_49Endpoints (packedInputs f6_49Shape 4 2)
      f6_49Perms (f6_49Witness 4 2) f6_49Tree = true := by
  decide +kernel

theorem f6_49Check4_3 :
    checkPackedMoves f6_49Endpoints (packedInputs f6_49Shape 4 3)
      f6_49Perms (f6_49Witness 4 3) f6_49Tree = true := by
  decide +kernel

theorem f6_49Check4_4 :
    checkPackedMoves f6_49Endpoints (packedInputs f6_49Shape 4 4)
      f6_49Perms (f6_49Witness 4 4) f6_49Tree = true := by
  decide +kernel

theorem f6_49Checks4 (first : ℕ) (hf : first ≤ 4) :
    checkPackedMoves f6_49Endpoints (packedInputs f6_49Shape 4 first)
      f6_49Perms (f6_49Witness 4 first) f6_49Tree = true := by
  interval_cases first
  · exact f6_49Check4_0
  · exact f6_49Check4_1
  · exact f6_49Check4_2
  · exact f6_49Check4_3
  · exact f6_49Check4_4

end MostafaLeaf
