/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Reduction/ResidualCount3
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/ScoreTransfer
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Determine the length of the residual three-core cover. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Reduction.MostafaResidualCover
open MostafaLeaf
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem residualCount3 : (residualCoreCover 3).length = 364 := by
  decide +kernel
