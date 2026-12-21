/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Reduction/TrySingleCode
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/ScoreTransfer
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Certify the strict check for an explicit connected subdivision code. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Subdivision.MostafaCover

open MostafaSubdivision MostafaLeaf

def representative : Code 3 4 :=
  ⟨![0,1,1,2], ![1,2,2,2], ![0,0,1,6]⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem tryMostafaSingleCode : checkCode representative = true := by decide +kernel
