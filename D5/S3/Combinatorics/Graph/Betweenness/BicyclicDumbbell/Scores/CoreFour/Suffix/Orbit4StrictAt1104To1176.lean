/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/Orbit4StrictAt1104To1176
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Join consecutive strict four-core score intervals from 1104 through 1175. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From1008.Orbit4At1104N12Extra
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From1008.Orbit4At1116N12Extra
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From1008.Orbit4At1128N12Extra
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From1008.Orbit4At1140N12Extra
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From1008.Orbit4At1152N12Extra
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From1008.Orbit4At1164N12

open MostafaFourCore

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem fourCoreBlock1104 :
    ScoresOnRange 4 MostafaK4Gap.exportedKeys4 1104 72 :=
  scoresOnRange_append (start := 1104) (a := 12) (b := 60) mostafaFourCoreSlice1104 <|
  scoresOnRange_append (start := 1116) (a := 12) (b := 48) mostafaFourCoreSlice1116 <|
  scoresOnRange_append (start := 1128) (a := 12) (b := 36) mostafaFourCoreSlice1128 <|
  scoresOnRange_append (start := 1140) (a := 12) (b := 24) mostafaFourCoreSlice1140 <|
  scoresOnRange_append (start := 1152) (a := 12) (b := 12) mostafaFourCoreSlice1152 <|
  mostafaFourCoreSlice1164

macro "mostafaFourCoreBlock1104" : term => `(fourCoreBlock1104)
