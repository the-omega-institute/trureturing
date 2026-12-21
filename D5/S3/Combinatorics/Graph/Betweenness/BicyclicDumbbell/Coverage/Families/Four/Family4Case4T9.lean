/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Families/Four/Family4Case4T9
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
theorem f4_4Check9_0 :
    checkPackedMoves f4_4Endpoints (packedInputs f4_4Shape 9 0)
      f4_4Perms (f4_4Witness 9 0) f4_4Tree = true := by
  decide +kernel

theorem f4_4Check9_1 :
    checkPackedMoves f4_4Endpoints (packedInputs f4_4Shape 9 1)
      f4_4Perms (f4_4Witness 9 1) f4_4Tree = true := by
  decide +kernel

theorem f4_4Check9_2 :
    checkPackedMoves f4_4Endpoints (packedInputs f4_4Shape 9 2)
      f4_4Perms (f4_4Witness 9 2) f4_4Tree = true := by
  decide +kernel

theorem f4_4Check9_3 :
    checkPackedMoves f4_4Endpoints (packedInputs f4_4Shape 9 3)
      f4_4Perms (f4_4Witness 9 3) f4_4Tree = true := by
  decide +kernel

theorem f4_4Check9_4 :
    checkPackedMoves f4_4Endpoints (packedInputs f4_4Shape 9 4)
      f4_4Perms (f4_4Witness 9 4) f4_4Tree = true := by
  decide +kernel

theorem f4_4Check9_5 :
    checkPackedMoves f4_4Endpoints (packedInputs f4_4Shape 9 5)
      f4_4Perms (f4_4Witness 9 5) f4_4Tree = true := by
  decide +kernel

theorem f4_4Check9_6 :
    checkPackedMoves f4_4Endpoints (packedInputs f4_4Shape 9 6)
      f4_4Perms (f4_4Witness 9 6) f4_4Tree = true := by
  decide +kernel

theorem f4_4Check9_7 :
    checkPackedMoves f4_4Endpoints (packedInputs f4_4Shape 9 7)
      f4_4Perms (f4_4Witness 9 7) f4_4Tree = true := by
  decide +kernel

theorem f4_4Check9_8 :
    checkPackedMoves f4_4Endpoints (packedInputs f4_4Shape 9 8)
      f4_4Perms (f4_4Witness 9 8) f4_4Tree = true := by
  decide +kernel

theorem f4_4Check9_9 :
    checkPackedMoves f4_4Endpoints (packedInputs f4_4Shape 9 9)
      f4_4Perms (f4_4Witness 9 9) f4_4Tree = true := by
  decide +kernel

theorem f4_4Checks9 (first : ℕ) (hf : first ≤ 9) :
    checkPackedMoves f4_4Endpoints (packedInputs f4_4Shape 9 first)
      f4_4Perms (f4_4Witness 9 first) f4_4Tree = true := by
  interval_cases first
  · exact f4_4Check9_0
  · exact f4_4Check9_1
  · exact f4_4Check9_2
  · exact f4_4Check9_3
  · exact f4_4Check9_4
  · exact f4_4Check9_5
  · exact f4_4Check9_6
  · exact f4_4Check9_7
  · exact f4_4Check9_8
  · exact f4_4Check9_9

end MostafaLeaf
