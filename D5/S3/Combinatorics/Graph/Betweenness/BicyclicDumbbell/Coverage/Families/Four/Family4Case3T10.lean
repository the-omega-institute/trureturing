/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Families/Four/Family4Case3T10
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
theorem f4_3Check10_0 :
    checkPackedMoves f4_3Endpoints (packedInputs f4_3Shape 10 0)
      f4_3Perms (f4_3Witness 10 0) f4_3Tree = true := by
  decide +kernel

theorem f4_3Check10_1 :
    checkPackedMoves f4_3Endpoints (packedInputs f4_3Shape 10 1)
      f4_3Perms (f4_3Witness 10 1) f4_3Tree = true := by
  decide +kernel

theorem f4_3Check10_2 :
    checkPackedMoves f4_3Endpoints (packedInputs f4_3Shape 10 2)
      f4_3Perms (f4_3Witness 10 2) f4_3Tree = true := by
  decide +kernel

theorem f4_3Check10_3 :
    checkPackedMoves f4_3Endpoints (packedInputs f4_3Shape 10 3)
      f4_3Perms (f4_3Witness 10 3) f4_3Tree = true := by
  decide +kernel

theorem f4_3Check10_4 :
    checkPackedMoves f4_3Endpoints (packedInputs f4_3Shape 10 4)
      f4_3Perms (f4_3Witness 10 4) f4_3Tree = true := by
  decide +kernel

theorem f4_3Check10_5 :
    checkPackedMoves f4_3Endpoints (packedInputs f4_3Shape 10 5)
      f4_3Perms (f4_3Witness 10 5) f4_3Tree = true := by
  decide +kernel

theorem f4_3Check10_6 :
    checkPackedMoves f4_3Endpoints (packedInputs f4_3Shape 10 6)
      f4_3Perms (f4_3Witness 10 6) f4_3Tree = true := by
  decide +kernel

theorem f4_3Check10_7 :
    checkPackedMoves f4_3Endpoints (packedInputs f4_3Shape 10 7)
      f4_3Perms (f4_3Witness 10 7) f4_3Tree = true := by
  decide +kernel

theorem f4_3Check10_8 :
    checkPackedMoves f4_3Endpoints (packedInputs f4_3Shape 10 8)
      f4_3Perms (f4_3Witness 10 8) f4_3Tree = true := by
  decide +kernel

theorem f4_3Check10_9 :
    checkPackedMoves f4_3Endpoints (packedInputs f4_3Shape 10 9)
      f4_3Perms (f4_3Witness 10 9) f4_3Tree = true := by
  decide +kernel

theorem f4_3Check10_10 :
    checkPackedMoves f4_3Endpoints (packedInputs f4_3Shape 10 10)
      f4_3Perms (f4_3Witness 10 10) f4_3Tree = true := by
  decide +kernel

theorem f4_3Checks10 (first : ℕ) (hf : first ≤ 10) :
    checkPackedMoves f4_3Endpoints (packedInputs f4_3Shape 10 first)
      f4_3Perms (f4_3Witness 10 first) f4_3Tree = true := by
  interval_cases first
  · exact f4_3Check10_0
  · exact f4_3Check10_1
  · exact f4_3Check10_2
  · exact f4_3Check10_3
  · exact f4_3Check10_4
  · exact f4_3Check10_5
  · exact f4_3Check10_6
  · exact f4_3Check10_7
  · exact f4_3Check10_8
  · exact f4_3Check10_9
  · exact f4_3Check10_10

end MostafaLeaf
