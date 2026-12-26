/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/Orbit4StrictAt960To1032
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Join consecutive strict four-core score intervals from 960 through 1031. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From0600.Orbit4At960N12Extra
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From0600.Orbit4At972N12Extra
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From0600.Orbit4At984N12
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From0600.Orbit4At996N12
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From1008.Orbit4At1008N12
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From1008.Orbit4At1020N12

open MostafaFourCore

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem fourCoreBlock960 :
    ScoresOnRange 4 MostafaK4Gap.exportedKeys4 960 72 :=
  scoresOnRange_append (start := 960) (a := 12) (b := 60) mostafaFourCoreSlice960 <|
  scoresOnRange_append (start := 972) (a := 12) (b := 48) mostafaFourCoreSlice972 <|
  scoresOnRange_append (start := 984) (a := 12) (b := 36) mostafaFourCoreSlice984 <|
  scoresOnRange_append (start := 996) (a := 12) (b := 24) mostafaFourCoreSlice996 <|
  scoresOnRange_append (start := 1008) (a := 12) (b := 12) mostafaFourCoreSlice1008 <|
  mostafaFourCoreSlice1020

macro "mostafaFourCoreBlock960" : term => `(fourCoreBlock960)
