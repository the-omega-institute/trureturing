/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Orbits/OrbitCount5
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Orbits/MostafaOrbitUse
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Determine the number of five-core orbit representatives. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Orbits.MostafaOrbits
open MostafaLeaf
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem orbitCount5 : (orbitKeys 5).length = 150 := by
  decide +kernel
