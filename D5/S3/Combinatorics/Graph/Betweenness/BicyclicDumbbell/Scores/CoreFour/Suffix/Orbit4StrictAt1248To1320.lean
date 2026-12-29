/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/Orbit4StrictAt1248To1320
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Join consecutive strict four-core score intervals from 1248 through 1319. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From1008.Orbit4At1248N12
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From1008.Orbit4At1260N12
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From1008.Orbit4At1272N12
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From1008.Orbit4At1284N12
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From1008.Orbit4At1296N12
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From1008.Orbit4At1308N12

open MostafaFourCore

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem fourCoreBlock1248 :
    ScoresOnRange 4 MostafaK4Gap.exportedKeys4 1248 72 :=
  scoresOnRange_append (start := 1248) (a := 12) (b := 60) mostafaFourCoreSlice1248 <|
  scoresOnRange_append (start := 1260) (a := 12) (b := 48) mostafaFourCoreSlice1260 <|
  scoresOnRange_append (start := 1272) (a := 12) (b := 36) mostafaFourCoreSlice1272 <|
  scoresOnRange_append (start := 1284) (a := 12) (b := 24) mostafaFourCoreSlice1284 <|
  scoresOnRange_append (start := 1296) (a := 12) (b := 12) mostafaFourCoreSlice1296 <|
  mostafaFourCoreSlice1308

macro "mostafaFourCoreBlock1248" : term => `(fourCoreBlock1248)
