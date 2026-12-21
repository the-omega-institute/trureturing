/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Families/Four/Family4Case4T11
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
theorem f4_4Check11_0 :
    checkPackedMoves f4_4Endpoints (packedInputs f4_4Shape 11 0)
      f4_4Perms (f4_4Witness 11 0) f4_4Tree = true := by
  decide +kernel

theorem f4_4Check11_1 :
    checkPackedMoves f4_4Endpoints (packedInputs f4_4Shape 11 1)
      f4_4Perms (f4_4Witness 11 1) f4_4Tree = true := by
  decide +kernel

theorem f4_4Check11_2 :
    checkPackedMoves f4_4Endpoints (packedInputs f4_4Shape 11 2)
      f4_4Perms (f4_4Witness 11 2) f4_4Tree = true := by
  decide +kernel

theorem f4_4Check11_3 :
    checkPackedMoves f4_4Endpoints (packedInputs f4_4Shape 11 3)
      f4_4Perms (f4_4Witness 11 3) f4_4Tree = true := by
  decide +kernel

theorem f4_4Check11_4 :
    checkPackedMoves f4_4Endpoints (packedInputs f4_4Shape 11 4)
      f4_4Perms (f4_4Witness 11 4) f4_4Tree = true := by
  decide +kernel

theorem f4_4Check11_5 :
    checkPackedMoves f4_4Endpoints (packedInputs f4_4Shape 11 5)
      f4_4Perms (f4_4Witness 11 5) f4_4Tree = true := by
  decide +kernel

theorem f4_4Check11_6 :
    checkPackedMoves f4_4Endpoints (packedInputs f4_4Shape 11 6)
      f4_4Perms (f4_4Witness 11 6) f4_4Tree = true := by
  decide +kernel

theorem f4_4Check11_7 :
    checkPackedMoves f4_4Endpoints (packedInputs f4_4Shape 11 7)
      f4_4Perms (f4_4Witness 11 7) f4_4Tree = true := by
  decide +kernel

theorem f4_4Check11_8 :
    checkPackedMoves f4_4Endpoints (packedInputs f4_4Shape 11 8)
      f4_4Perms (f4_4Witness 11 8) f4_4Tree = true := by
  decide +kernel

theorem f4_4Check11_9 :
    checkPackedMoves f4_4Endpoints (packedInputs f4_4Shape 11 9)
      f4_4Perms (f4_4Witness 11 9) f4_4Tree = true := by
  decide +kernel

theorem f4_4Check11_10 :
    checkPackedMoves f4_4Endpoints (packedInputs f4_4Shape 11 10)
      f4_4Perms (f4_4Witness 11 10) f4_4Tree = true := by
  decide +kernel

theorem f4_4Check11_11 :
    checkPackedMoves f4_4Endpoints (packedInputs f4_4Shape 11 11)
      f4_4Perms (f4_4Witness 11 11) f4_4Tree = true := by
  decide +kernel

theorem f4_4Checks11 (first : ℕ) (hf : first ≤ 11) :
    checkPackedMoves f4_4Endpoints (packedInputs f4_4Shape 11 first)
      f4_4Perms (f4_4Witness 11 first) f4_4Tree = true := by
  interval_cases first
  · exact f4_4Check11_0
  · exact f4_4Check11_1
  · exact f4_4Check11_2
  · exact f4_4Check11_3
  · exact f4_4Check11_4
  · exact f4_4Check11_5
  · exact f4_4Check11_6
  · exact f4_4Check11_7
  · exact f4_4Check11_8
  · exact f4_4Check11_9
  · exact f4_4Check11_10
  · exact f4_4Check11_11

end MostafaLeaf
