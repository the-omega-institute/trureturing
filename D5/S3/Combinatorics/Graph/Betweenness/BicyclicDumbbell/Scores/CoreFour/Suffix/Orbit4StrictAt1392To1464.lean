/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/Orbit4StrictAt1392To1464
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Join consecutive strict four-core score intervals from 1392 through 1463. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From1008.Orbit4At1392N12
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From1008.Orbit4At1404N12
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From1416.Orbit4At1416N12
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From1416.Orbit4At1428N12
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From1416.Orbit4At1440N12
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From1416.Orbit4At1452N12

open MostafaFourCore

namespace Orbit4StrictAt1392To1464

set_option maxRecDepth 40000
set_option maxHeartbeats 0

theorem strictBlock :
    ScoresOnRange 4 MostafaK4Gap.exportedKeys4 1392 72 :=
  (scoresOnRange_append Orbit4At1392N12.slice1392 (scoresOnRange_append Orbit4At1404N12.slice1404 (scoresOnRange_append Orbit4At1416N12.slice1416 (scoresOnRange_append Orbit4At1428N12.slice1428 (scoresOnRange_append Orbit4At1440N12.slice1440 Orbit4At1452N12.slice1452)))))

end Orbit4StrictAt1392To1464
