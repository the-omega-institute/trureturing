/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/Orbit4StrictAt1536To1608
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Join consecutive strict four-core score intervals from 1536 through 1607. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From1416.Orbit4At1536N12
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From1416.Orbit4At1548N12
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From1416.Orbit4At1560N12
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From1416.Orbit4At1572N12
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From1416.Orbit4At1584N12
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From1416.Orbit4At1596N12

open MostafaFourCore

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem fourCoreBlock1536 :
    ScoresOnRange 4 MostafaK4Gap.exportedKeys4 1536 72 :=
  scoresOnRange_append (start := 1536) (a := 12) (b := 60) mostafaFourCoreSlice1536 <|
  scoresOnRange_append (start := 1548) (a := 12) (b := 48) mostafaFourCoreSlice1548 <|
  scoresOnRange_append (start := 1560) (a := 12) (b := 36) mostafaFourCoreSlice1560 <|
  scoresOnRange_append (start := 1572) (a := 12) (b := 24) mostafaFourCoreSlice1572 <|
  scoresOnRange_append (start := 1584) (a := 12) (b := 12) mostafaFourCoreSlice1584 <|
  mostafaFourCoreSlice1596

macro "mostafaFourCoreBlock1536" : term => `(fourCoreBlock1536)
