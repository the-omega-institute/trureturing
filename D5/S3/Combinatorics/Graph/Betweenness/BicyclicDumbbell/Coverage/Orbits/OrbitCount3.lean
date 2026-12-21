/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Orbits/OrbitCount3
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Orbits/MostafaOrbitUse
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Determine the number of three-core orbit representatives. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Orbits.MostafaOrbits
open MostafaLeaf
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem orbitCount3 : (orbitKeys 3).length = 364 := by
  decide +kernel
