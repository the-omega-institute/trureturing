/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Families/Four/Family4Case4T7
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/ScoreTransfer
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Check packed representatives over a fixed subdivision budget. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Families.Four.Family4Case4Data
open MostafaLeaf
namespace MostafaLeaf
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option linter.unusedTactic false
theorem f4_4Check7_0 :
    checkPackedMoves f4_4Endpoints (packedInputs f4_4Shape 7 0)
      f4_4Perms (f4_4Witness 7 0) f4_4Tree = true := by
  decide +kernel

theorem f4_4Check7_1 :
    checkPackedMoves f4_4Endpoints (packedInputs f4_4Shape 7 1)
      f4_4Perms (f4_4Witness 7 1) f4_4Tree = true := by
  decide +kernel

theorem f4_4Check7_2 :
    checkPackedMoves f4_4Endpoints (packedInputs f4_4Shape 7 2)
      f4_4Perms (f4_4Witness 7 2) f4_4Tree = true := by
  decide +kernel

theorem f4_4Check7_3 :
    checkPackedMoves f4_4Endpoints (packedInputs f4_4Shape 7 3)
      f4_4Perms (f4_4Witness 7 3) f4_4Tree = true := by
  decide +kernel

theorem f4_4Check7_4 :
    checkPackedMoves f4_4Endpoints (packedInputs f4_4Shape 7 4)
      f4_4Perms (f4_4Witness 7 4) f4_4Tree = true := by
  decide +kernel

theorem f4_4Check7_5 :
    checkPackedMoves f4_4Endpoints (packedInputs f4_4Shape 7 5)
      f4_4Perms (f4_4Witness 7 5) f4_4Tree = true := by
  decide +kernel

theorem f4_4Check7_6 :
    checkPackedMoves f4_4Endpoints (packedInputs f4_4Shape 7 6)
      f4_4Perms (f4_4Witness 7 6) f4_4Tree = true := by
  decide +kernel

theorem f4_4Check7_7 :
    checkPackedMoves f4_4Endpoints (packedInputs f4_4Shape 7 7)
      f4_4Perms (f4_4Witness 7 7) f4_4Tree = true := by
  decide +kernel

theorem f4_4Checks7 (first : ℕ) (hf : first ≤ 7) :
    checkPackedMoves f4_4Endpoints (packedInputs f4_4Shape 7 first)
      f4_4Perms (f4_4Witness 7 first) f4_4Tree = true := by
  interval_cases first
  · exact f4_4Check7_0
  · exact f4_4Check7_1
  · exact f4_4Check7_2
  · exact f4_4Check7_3
  · exact f4_4Check7_4
  · exact f4_4Check7_5
  · exact f4_4Check7_6
  · exact f4_4Check7_7

end MostafaLeaf
