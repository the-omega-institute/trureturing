/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Families/Four/Family4Case2T8
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/ScoreTransfer
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Check packed representatives over a fixed subdivision budget. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Families.Four.Family4Case2Data
open MostafaLeaf
namespace MostafaLeaf
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option linter.unusedTactic false
theorem f4_2Check8_0 :
    checkPackedMoves f4_2Endpoints (packedInputs f4_2Shape 8 0)
      f4_2Perms (f4_2Witness 8 0) f4_2Tree = true := by
  decide +kernel

theorem f4_2Check8_1 :
    checkPackedMoves f4_2Endpoints (packedInputs f4_2Shape 8 1)
      f4_2Perms (f4_2Witness 8 1) f4_2Tree = true := by
  decide +kernel

theorem f4_2Check8_2 :
    checkPackedMoves f4_2Endpoints (packedInputs f4_2Shape 8 2)
      f4_2Perms (f4_2Witness 8 2) f4_2Tree = true := by
  decide +kernel

theorem f4_2Check8_3 :
    checkPackedMoves f4_2Endpoints (packedInputs f4_2Shape 8 3)
      f4_2Perms (f4_2Witness 8 3) f4_2Tree = true := by
  decide +kernel

theorem f4_2Check8_4 :
    checkPackedMoves f4_2Endpoints (packedInputs f4_2Shape 8 4)
      f4_2Perms (f4_2Witness 8 4) f4_2Tree = true := by
  decide +kernel

theorem f4_2Check8_5 :
    checkPackedMoves f4_2Endpoints (packedInputs f4_2Shape 8 5)
      f4_2Perms (f4_2Witness 8 5) f4_2Tree = true := by
  decide +kernel

theorem f4_2Check8_6 :
    checkPackedMoves f4_2Endpoints (packedInputs f4_2Shape 8 6)
      f4_2Perms (f4_2Witness 8 6) f4_2Tree = true := by
  decide +kernel

theorem f4_2Check8_7 :
    checkPackedMoves f4_2Endpoints (packedInputs f4_2Shape 8 7)
      f4_2Perms (f4_2Witness 8 7) f4_2Tree = true := by
  decide +kernel

theorem f4_2Check8_8 :
    checkPackedMoves f4_2Endpoints (packedInputs f4_2Shape 8 8)
      f4_2Perms (f4_2Witness 8 8) f4_2Tree = true := by
  decide +kernel

theorem f4_2Checks8 (first : ℕ) (hf : first ≤ 8) :
    checkPackedMoves f4_2Endpoints (packedInputs f4_2Shape 8 first)
      f4_2Perms (f4_2Witness 8 first) f4_2Tree = true := by
  interval_cases first
  · exact f4_2Check8_0
  · exact f4_2Check8_1
  · exact f4_2Check8_2
  · exact f4_2Check8_3
  · exact f4_2Check8_4
  · exact f4_2Check8_5
  · exact f4_2Check8_6
  · exact f4_2Check8_7
  · exact f4_2Check8_8

end MostafaLeaf
