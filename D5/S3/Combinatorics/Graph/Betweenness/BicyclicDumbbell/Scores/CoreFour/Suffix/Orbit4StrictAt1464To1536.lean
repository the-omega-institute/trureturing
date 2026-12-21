/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/Orbit4StrictAt1464To1536
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Join consecutive strict four-core score intervals from 1464 through 1535. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From1416.Orbit4At1464N12
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From1416.Orbit4At1476N12
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From1416.Orbit4At1488N12
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From1416.Orbit4At1500N12
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From1416.Orbit4At1512N12
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From1416.Orbit4At1524N12

open MostafaFourCore

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem fourCoreBlock1464 :
    ScoresOnRange 4 MostafaK4Gap.exportedKeys4 1464 72 :=
  scoresOnRange_append (start := 1464) (a := 12) (b := 60) mostafaFourCoreSlice1464 <|
  scoresOnRange_append (start := 1476) (a := 12) (b := 48) mostafaFourCoreSlice1476 <|
  scoresOnRange_append (start := 1488) (a := 12) (b := 36) mostafaFourCoreSlice1488 <|
  scoresOnRange_append (start := 1500) (a := 12) (b := 24) mostafaFourCoreSlice1500 <|
  scoresOnRange_append (start := 1512) (a := 12) (b := 12) mostafaFourCoreSlice1512 <|
  mostafaFourCoreSlice1524

macro "mostafaFourCoreBlock1464" : term => `(fourCoreBlock1464)
