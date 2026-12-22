/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Reduction/TrySingleCode
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Orbits/MostafaOrbitUse
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Give the distinguished three-core subdivision code. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Subdivision.MostafaCover

open MostafaSubdivision MostafaLeaf

def representative : Code 3 4 :=
  ⟨![0,1,1,2], ![1,2,2,2], ![0,0,1,6]⟩
