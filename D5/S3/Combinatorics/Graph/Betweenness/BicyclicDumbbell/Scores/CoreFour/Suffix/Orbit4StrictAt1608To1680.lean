/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/Orbit4StrictAt1608To1680
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Join consecutive strict four-core score intervals from 1608 through 1679. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From1416.Orbit4At1608N12
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From1416.Orbit4At1620N12
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From1416.Orbit4At1632N12
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From1416.Orbit4At1644N12
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From1416.Orbit4At1656N12
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From1416.Orbit4At1668N12

open MostafaFourCore

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem fourCoreBlock1608 :
    ScoresOnRange 4 MostafaK4Gap.exportedKeys4 1608 72 :=
  scoresOnRange_append (start := 1608) (a := 12) (b := 60) mostafaFourCoreSlice1608 <|
  scoresOnRange_append (start := 1620) (a := 12) (b := 48) mostafaFourCoreSlice1620 <|
  scoresOnRange_append (start := 1632) (a := 12) (b := 36) mostafaFourCoreSlice1632 <|
  scoresOnRange_append (start := 1644) (a := 12) (b := 24) mostafaFourCoreSlice1644 <|
  scoresOnRange_append (start := 1656) (a := 12) (b := 12) mostafaFourCoreSlice1656 <|
  mostafaFourCoreSlice1668

macro "mostafaFourCoreBlock1608" : term => `(fourCoreBlock1608)
