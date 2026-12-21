/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/Orbit4StrictAt1320To1392
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Join consecutive strict four-core score intervals from 1320 through 1391. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From1008.Orbit4At1320N12
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From1008.Orbit4At1332N12
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From1008.Orbit4At1344N12
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From1008.Orbit4At1356N12
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From1008.Orbit4At1368N12
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From1008.Orbit4At1380N12

open MostafaFourCore

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem fourCoreBlock1320 :
    ScoresOnRange 4 MostafaK4Gap.exportedKeys4 1320 72 :=
  scoresOnRange_append (start := 1320) (a := 12) (b := 60) mostafaFourCoreSlice1320 <|
  scoresOnRange_append (start := 1332) (a := 12) (b := 48) mostafaFourCoreSlice1332 <|
  scoresOnRange_append (start := 1344) (a := 12) (b := 36) mostafaFourCoreSlice1344 <|
  scoresOnRange_append (start := 1356) (a := 12) (b := 24) mostafaFourCoreSlice1356 <|
  scoresOnRange_append (start := 1368) (a := 12) (b := 12) mostafaFourCoreSlice1368 <|
  mostafaFourCoreSlice1380

macro "mostafaFourCoreBlock1320" : term => `(fourCoreBlock1320)
