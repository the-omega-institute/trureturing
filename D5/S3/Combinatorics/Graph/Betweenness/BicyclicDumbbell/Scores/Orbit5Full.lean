/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/Orbit5Full
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Orbits/MostafaOrbitUse
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Establish every strict score obligation for the 5-core orbit list. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Orbits.ExplicitOrbit5
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFive.Orbit5At0N2
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFive.Orbit5At2N8
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFive.Orbit5At10N16
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFive.Orbit5At26N16
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFive.Orbit5At42N16
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFive.Orbit5At58N16
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFive.Orbit5At74N16
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFive.Orbit5At90N16
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFive.Orbit5At106N16
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFive.Orbit5At122N16
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFive.Orbit5At138N12

open MostafaLeaf MostafaSubdivision

namespace Orbit5Full

set_option maxRecDepth 40000
set_option maxHeartbeats 0


macro "mostafaFiveCoreScores" : term =>
  `(show MostafaFinal.ScoresOn 5 (explicitOrbitKeys5) from
      Eq.mpr (congrArg (MostafaFinal.ScoresOn 5) (show
    explicitOrbitKeys5 =
    Orbit5At0N2.keys ++
    Orbit5At2N8.keys ++
    Orbit5At10N16.keys ++
    Orbit5At26N16.keys ++
    Orbit5At42N16.keys ++
    Orbit5At58N16.keys ++
    Orbit5At74N16.keys ++
    Orbit5At90N16.keys ++
    Orbit5At106N16.keys ++
    Orbit5At122N16.keys ++
    Orbit5At138N12.keys
          from rfl)) (
        MostafaFinal.scoresOn_append.mpr ⟨
        MostafaFinal.scoresOn_append.mpr ⟨
        MostafaFinal.scoresOn_append.mpr ⟨
        MostafaFinal.scoresOn_append.mpr ⟨
        MostafaFinal.scoresOn_append.mpr ⟨
        MostafaFinal.scoresOn_append.mpr ⟨
        MostafaFinal.scoresOn_append.mpr ⟨
        MostafaFinal.scoresOn_append.mpr ⟨
        MostafaFinal.scoresOn_append.mpr ⟨
        MostafaFinal.scoresOn_append.mpr ⟨
        mostafaReplayOrbit5At0N2,
        mostafaReplayOrbit5At2N8⟩,
        mostafaReplayOrbit5At10N16⟩,
        mostafaReplayOrbit5At26N16⟩,
        mostafaReplayOrbit5At42N16⟩,
        mostafaReplayOrbit5At58N16⟩,
        mostafaReplayOrbit5At74N16⟩,
        mostafaReplayOrbit5At90N16⟩,
        mostafaReplayOrbit5At106N16⟩,
        mostafaReplayOrbit5At122N16⟩,
        mostafaReplayOrbit5At138N12⟩))

end Orbit5Full
