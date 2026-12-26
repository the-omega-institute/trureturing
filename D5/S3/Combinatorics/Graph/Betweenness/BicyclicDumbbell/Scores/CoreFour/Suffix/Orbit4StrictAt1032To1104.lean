/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/Orbit4StrictAt1032To1104
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Join consecutive strict four-core score intervals from 1032 through 1103. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From1008.Orbit4At1032N12
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From1008.Orbit4At1044N12
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From1008.Orbit4At1056N12
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From1008.Orbit4At1068N12Extra
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From1008.Orbit4At1080N12Extra
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From1008.Orbit4At1092N12Extra

open MostafaFourCore

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem fourCoreBlock1032 :
    ScoresOnRange 4 MostafaK4Gap.exportedKeys4 1032 72 :=
  scoresOnRange_append (start := 1032) (a := 12) (b := 60) mostafaFourCoreSlice1032 <|
  scoresOnRange_append (start := 1044) (a := 12) (b := 48) mostafaFourCoreSlice1044 <|
  scoresOnRange_append (start := 1056) (a := 12) (b := 36) mostafaFourCoreSlice1056 <|
  scoresOnRange_append (start := 1068) (a := 12) (b := 24) mostafaFourCoreSlice1068 <|
  scoresOnRange_append (start := 1080) (a := 12) (b := 12) mostafaFourCoreSlice1080 <|
  mostafaFourCoreSlice1092

macro "mostafaFourCoreBlock1032" : term => `(fourCoreBlock1032)
