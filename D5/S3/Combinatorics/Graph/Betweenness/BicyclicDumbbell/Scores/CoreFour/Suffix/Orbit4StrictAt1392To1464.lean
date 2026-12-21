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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem fourCoreBlock1392 :
    ScoresOnRange 4 MostafaK4Gap.exportedKeys4 1392 72 :=
  scoresOnRange_append (start := 1392) (a := 12) (b := 60) mostafaFourCoreSlice1392 <|
  scoresOnRange_append (start := 1404) (a := 12) (b := 48) mostafaFourCoreSlice1404 <|
  scoresOnRange_append (start := 1416) (a := 12) (b := 36) mostafaFourCoreSlice1416 <|
  scoresOnRange_append (start := 1428) (a := 12) (b := 24) mostafaFourCoreSlice1428 <|
  scoresOnRange_append (start := 1440) (a := 12) (b := 12) mostafaFourCoreSlice1440 <|
  mostafaFourCoreSlice1452

macro "mostafaFourCoreBlock1392" : term => `(fourCoreBlock1392)
