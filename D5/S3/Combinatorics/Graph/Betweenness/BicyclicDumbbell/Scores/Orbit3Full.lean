/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/Orbit3Full
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/Orbit3Full
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Establish every strict score obligation for the 3-core orbit list. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Orbits.ExplicitOrbit3
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreThree.Orbit3At0N2
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreThree.Orbit3At2N8
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreThree.Orbit3At10N16
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreThree.Orbit3At26N16
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreThree.Orbit3At42N16
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreThree.Orbit3At58N16
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreThree.Orbit3At74N16
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreThree.Orbit3At90N16
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreThree.Orbit3At106N16
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreThree.Orbit3At122N16
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreThree.Orbit3At138N16
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreThree.Orbit3At154N16
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreThree.Orbit3At170N16
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreThree.Orbit3At186N16
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreThree.Orbit3At202N16
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreThree.Orbit3At218N16
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreThree.Orbit3At234N16
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreThree.Orbit3At250N16
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreThree.Orbit3At266N16
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreThree.Orbit3At282N16
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreThree.Orbit3At298N16
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreThree.Orbit3At314N16
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreThree.Orbit3At330N16
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreThree.Orbit3At346N16
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreThree.Orbit3At362N2

open MostafaLeaf MostafaSubdivision

namespace Orbit3Full

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private theorem partition :
    explicitOrbitKeys3.tail =
    Orbit3At0N2.keys ++
    Orbit3At2N8.keys ++
    Orbit3At10N16.keys ++
    Orbit3At26N16.keys ++
    Orbit3At42N16.keys ++
    Orbit3At58N16.keys ++
    Orbit3At74N16.keys ++
    Orbit3At90N16.keys ++
    Orbit3At106N16.keys ++
    Orbit3At122N16.keys ++
    Orbit3At138N16.keys ++
    Orbit3At154N16.keys ++
    Orbit3At170N16.keys ++
    Orbit3At186N16.keys ++
    Orbit3At202N16.keys ++
    Orbit3At218N16.keys ++
    Orbit3At234N16.keys ++
    Orbit3At250N16.keys ++
    Orbit3At266N16.keys ++
    Orbit3At282N16.keys ++
    Orbit3At298N16.keys ++
    Orbit3At314N16.keys ++
    Orbit3At330N16.keys ++
    Orbit3At346N16.keys ++
    Orbit3At362N2.keys := rfl

theorem scores3 : MostafaFinal.ScoresOn 3 explicitOrbitKeys3.tail := by
  rw [partition]
  simp only [MostafaFinal.scoresOn_append,
    Orbit3At0N2.all_strict,
    Orbit3At2N8.all_strict,
    Orbit3At10N16.all_strict,
    Orbit3At26N16.all_strict,
    Orbit3At42N16.all_strict,
    Orbit3At58N16.all_strict,
    Orbit3At74N16.all_strict,
    Orbit3At90N16.all_strict,
    Orbit3At106N16.all_strict,
    Orbit3At122N16.all_strict,
    Orbit3At138N16.all_strict,
    Orbit3At154N16.all_strict,
    Orbit3At170N16.all_strict,
    Orbit3At186N16.all_strict,
    Orbit3At202N16.all_strict,
    Orbit3At218N16.all_strict,
    Orbit3At234N16.all_strict,
    Orbit3At250N16.all_strict,
    Orbit3At266N16.all_strict,
    Orbit3At282N16.all_strict,
    Orbit3At298N16.all_strict,
    Orbit3At314N16.all_strict,
    Orbit3At330N16.all_strict,
    Orbit3At346N16.all_strict,
    Orbit3At362N2.all_strict,
    and_self]

end Orbit3Full
