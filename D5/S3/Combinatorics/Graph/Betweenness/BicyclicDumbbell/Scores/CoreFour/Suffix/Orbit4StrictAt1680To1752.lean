/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/Orbit4StrictAt1680To1752
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Join consecutive strict four-core score intervals from 1680 through 1751. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From1416.Orbit4At1680N12
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From1416.Orbit4At1692N12
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From1416.Orbit4At1704N12
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From1416.Orbit4At1716N12
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From1416.Orbit4At1728N12
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From1416.Orbit4At1740N12

open MostafaFourCore

namespace Orbit4StrictAt1680To1752

set_option maxRecDepth 40000
set_option maxHeartbeats 0

theorem strictBlock :
    ScoresOnRange 4 MostafaK4Gap.exportedKeys4 1680 72 :=
  (scoresOnRange_append Orbit4At1680N12.slice1680 (scoresOnRange_append Orbit4At1692N12.slice1692 (scoresOnRange_append Orbit4At1704N12.slice1704 (scoresOnRange_append Orbit4At1716N12.slice1716 (scoresOnRange_append Orbit4At1728N12.slice1728 Orbit4At1740N12.slice1740)))))

end Orbit4StrictAt1680To1752
