/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/Orbit4StrictAt1176To1248
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Join consecutive strict four-core score intervals from 1176 through 1247. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From1008.Orbit4At1176N12
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From1008.Orbit4At1188N12
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From1008.Orbit4At1200N12
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From1008.Orbit4At1212N12
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From1008.Orbit4At1224N12
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From1008.Orbit4At1236N12

open MostafaFourCore

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem fourCoreBlock1176 :
    ScoresOnRange 4 MostafaK4Gap.exportedKeys4 1176 72 :=
  scoresOnRange_append (start := 1176) (a := 12) (b := 60) mostafaFourCoreSlice1176 <|
  scoresOnRange_append (start := 1188) (a := 12) (b := 48) mostafaFourCoreSlice1188 <|
  scoresOnRange_append (start := 1200) (a := 12) (b := 36) mostafaFourCoreSlice1200 <|
  scoresOnRange_append (start := 1212) (a := 12) (b := 24) mostafaFourCoreSlice1212 <|
  scoresOnRange_append (start := 1224) (a := 12) (b := 12) mostafaFourCoreSlice1224 <|
  mostafaFourCoreSlice1236

macro "mostafaFourCoreBlock1176" : term => `(fourCoreBlock1176)
