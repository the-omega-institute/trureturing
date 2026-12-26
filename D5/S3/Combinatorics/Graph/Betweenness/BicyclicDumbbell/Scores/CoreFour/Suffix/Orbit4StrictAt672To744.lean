/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/Orbit4StrictAt672To744
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Join consecutive strict four-core score intervals from 672 through 743. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From0600.Orbit4At672N12
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From0600.Orbit4At684N12Extra
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From0600.Orbit4At696N12Extra
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From0600.Orbit4At708N12Extra
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From0600.Orbit4At720N12Extra
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From0600.Orbit4At732N12

open MostafaFourCore

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem fourCoreBlock672 :
    ScoresOnRange 4 MostafaK4Gap.exportedKeys4 672 72 :=
  scoresOnRange_append (start := 672) (a := 12) (b := 60) mostafaFourCoreSlice672 <|
  scoresOnRange_append (start := 684) (a := 12) (b := 48) mostafaFourCoreSlice684 <|
  scoresOnRange_append (start := 696) (a := 12) (b := 36) mostafaFourCoreSlice696 <|
  scoresOnRange_append (start := 708) (a := 12) (b := 24) mostafaFourCoreSlice708 <|
  scoresOnRange_append (start := 720) (a := 12) (b := 12) mostafaFourCoreSlice720 <|
  mostafaFourCoreSlice732

macro "mostafaFourCoreBlock672" : term => `(fourCoreBlock672)
