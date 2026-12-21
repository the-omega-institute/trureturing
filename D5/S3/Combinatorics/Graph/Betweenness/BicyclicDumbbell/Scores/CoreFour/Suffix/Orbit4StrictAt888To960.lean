/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/Orbit4StrictAt888To960
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Join consecutive strict four-core score intervals from 888 through 959. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From0600.Orbit4At888N12Extra
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From0600.Orbit4At900N12Extra
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From0600.Orbit4At912N12Extra
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From0600.Orbit4At924N12Extra
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From0600.Orbit4At936N12Extra
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From0600.Orbit4At948N12Extra

open MostafaFourCore

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem fourCoreBlock888 :
    ScoresOnRange 4 MostafaK4Gap.exportedKeys4 888 72 :=
  scoresOnRange_append (start := 888) (a := 12) (b := 60) mostafaFourCoreSlice888 <|
  scoresOnRange_append (start := 900) (a := 12) (b := 48) mostafaFourCoreSlice900 <|
  scoresOnRange_append (start := 912) (a := 12) (b := 36) mostafaFourCoreSlice912 <|
  scoresOnRange_append (start := 924) (a := 12) (b := 24) mostafaFourCoreSlice924 <|
  scoresOnRange_append (start := 936) (a := 12) (b := 12) mostafaFourCoreSlice936 <|
  mostafaFourCoreSlice948

macro "mostafaFourCoreBlock888" : term => `(fourCoreBlock888)
