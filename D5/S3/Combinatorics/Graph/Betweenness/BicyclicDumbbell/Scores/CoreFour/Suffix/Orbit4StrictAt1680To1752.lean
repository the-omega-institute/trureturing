/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/Orbit4StrictAt1680To1752
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Join consecutive strict four-core score intervals from 1680 through 1751. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From1416.Orbit4At1680N12
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From1416.Orbit4At1692N12
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From1416.Orbit4At1704N12
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From1416.Orbit4At1716N12
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From1416.Orbit4At1728N12
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From1416.Orbit4At1740N12

open MostafaFourCore

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem fourCoreBlock1680 :
    ScoresOnRange 4 MostafaK4Gap.exportedKeys4 1680 72 :=
  scoresOnRange_append (start := 1680) (a := 12) (b := 60) mostafaFourCoreSlice1680 <|
  scoresOnRange_append (start := 1692) (a := 12) (b := 48) mostafaFourCoreSlice1692 <|
  scoresOnRange_append (start := 1704) (a := 12) (b := 36) mostafaFourCoreSlice1704 <|
  scoresOnRange_append (start := 1716) (a := 12) (b := 24) mostafaFourCoreSlice1716 <|
  scoresOnRange_append (start := 1728) (a := 12) (b := 12) mostafaFourCoreSlice1728 <|
  mostafaFourCoreSlice1740

macro "mostafaFourCoreBlock1680" : term => `(fourCoreBlock1680)
