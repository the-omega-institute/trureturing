/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/Orbit4StrictAt1752To1815
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Join consecutive strict four-core score intervals from 1752 through 1814. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From1416.Orbit4At1752N12
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From1416.Orbit4At1764N12
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From1416.Orbit4At1776N12
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From1416.Orbit4At1788N12
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From1416.Orbit4At1800N12
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From1416.Orbit4At1812N3

open MostafaFourCore

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem fourCoreBlock1752 :
    ScoresOnRange 4 MostafaK4Gap.exportedKeys4 1752 63 :=
  scoresOnRange_append (start := 1752) (a := 12) (b := 51) mostafaFourCoreSlice1752 <|
  scoresOnRange_append (start := 1764) (a := 12) (b := 39) mostafaFourCoreSlice1764 <|
  scoresOnRange_append (start := 1776) (a := 12) (b := 27) mostafaFourCoreSlice1776 <|
  scoresOnRange_append (start := 1788) (a := 12) (b := 15) mostafaFourCoreSlice1788 <|
  scoresOnRange_append (start := 1800) (a := 12) (b := 3) mostafaFourCoreSlice1800 <|
  mostafaFourCoreSlice1812

macro "mostafaFourCoreBlock1752" : term => `(fourCoreBlock1752)
