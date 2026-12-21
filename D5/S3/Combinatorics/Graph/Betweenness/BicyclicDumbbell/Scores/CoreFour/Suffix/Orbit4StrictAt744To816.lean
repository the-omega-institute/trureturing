/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/Orbit4StrictAt744To816
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Join consecutive strict four-core score intervals from 744 through 815. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From0600.Orbit4At744N12Extra
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From0600.Orbit4At756N12Extra
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From0600.Orbit4At768N12Extra
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From0600.Orbit4At780N12Extra
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From0600.Orbit4At792N12Extra
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From0600.Orbit4At804N12Extra

open MostafaFourCore

namespace Orbit4StrictAt744To816

set_option maxRecDepth 40000
set_option maxHeartbeats 0

theorem strictBlock :
    ScoresOnRange 4 MostafaK4Gap.exportedKeys4 744 72 :=
  (scoresOnRange_append Orbit4At744N12Extra.slice744 (scoresOnRange_append Orbit4At756N12Extra.slice756 (scoresOnRange_append Orbit4At768N12Extra.slice768 (scoresOnRange_append Orbit4At780N12Extra.slice780 (scoresOnRange_append Orbit4At792N12Extra.slice792 Orbit4At804N12Extra.slice804)))))

end Orbit4StrictAt744To816
