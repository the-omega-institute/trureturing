/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Families/Four/Family4Case3T6
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/ScoreTransfer
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Check packed representatives over a fixed subdivision budget. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Families.Four.Family4Case3Data
open MostafaLeaf
namespace MostafaLeaf
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option linter.unusedTactic false
theorem f4_3Check6_0 :
    checkPackedMoves f4_3Endpoints (packedInputs f4_3Shape 6 0)
      f4_3Perms (f4_3Witness 6 0) f4_3Tree = true := by
  decide +kernel

theorem f4_3Check6_1 :
    checkPackedMoves f4_3Endpoints (packedInputs f4_3Shape 6 1)
      f4_3Perms (f4_3Witness 6 1) f4_3Tree = true := by
  decide +kernel

theorem f4_3Check6_2 :
    checkPackedMoves f4_3Endpoints (packedInputs f4_3Shape 6 2)
      f4_3Perms (f4_3Witness 6 2) f4_3Tree = true := by
  decide +kernel

theorem f4_3Check6_3 :
    checkPackedMoves f4_3Endpoints (packedInputs f4_3Shape 6 3)
      f4_3Perms (f4_3Witness 6 3) f4_3Tree = true := by
  decide +kernel

theorem f4_3Check6_4 :
    checkPackedMoves f4_3Endpoints (packedInputs f4_3Shape 6 4)
      f4_3Perms (f4_3Witness 6 4) f4_3Tree = true := by
  decide +kernel

theorem f4_3Check6_5 :
    checkPackedMoves f4_3Endpoints (packedInputs f4_3Shape 6 5)
      f4_3Perms (f4_3Witness 6 5) f4_3Tree = true := by
  decide +kernel

theorem f4_3Check6_6 :
    checkPackedMoves f4_3Endpoints (packedInputs f4_3Shape 6 6)
      f4_3Perms (f4_3Witness 6 6) f4_3Tree = true := by
  decide +kernel

theorem f4_3Checks6 (first : ℕ) (hf : first ≤ 6) :
    checkPackedMoves f4_3Endpoints (packedInputs f4_3Shape 6 first)
      f4_3Perms (f4_3Witness 6 first) f4_3Tree = true := by
  interval_cases first
  · exact f4_3Check6_0
  · exact f4_3Check6_1
  · exact f4_3Check6_2
  · exact f4_3Check6_3
  · exact f4_3Check6_4
  · exact f4_3Check6_5
  · exact f4_3Check6_6

end MostafaLeaf
