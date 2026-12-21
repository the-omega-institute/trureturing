/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Orbits/PermCounts
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Orbits/MostafaOrbitUse
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Check the complete permutations for small core orders. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Orbits.MostafaOrbits
open MostafaLeaf
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem degreePermCounts : ((degreePerms 3).length, (degreePerms 4).length,
      (degreePerms 5).length, (degreePerms 6).length) = (1,6,4,48) := by
  decide +kernel
