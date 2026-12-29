/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/Orbit4StrictAt744To816
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Join consecutive strict four-core score intervals from 744 through 815. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From0600.Orbit4At744N12Extra
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From0600.Orbit4At756N12Extra
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From0600.Orbit4At768N12Extra
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From0600.Orbit4At780N12Extra
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From0600.Orbit4At792N12Extra
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From0600.Orbit4At804N12Extra

open MostafaFourCore

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem fourCoreBlock744 :
    ScoresOnRange 4 MostafaK4Gap.exportedKeys4 744 72 :=
  scoresOnRange_append (start := 744) (a := 12) (b := 60) mostafaFourCoreSlice744 <|
  scoresOnRange_append (start := 756) (a := 12) (b := 48) mostafaFourCoreSlice756 <|
  scoresOnRange_append (start := 768) (a := 12) (b := 36) mostafaFourCoreSlice768 <|
  scoresOnRange_append (start := 780) (a := 12) (b := 24) mostafaFourCoreSlice780 <|
  scoresOnRange_append (start := 792) (a := 12) (b := 12) mostafaFourCoreSlice792 <|
  mostafaFourCoreSlice804

macro "mostafaFourCoreBlock744" : term => `(fourCoreBlock744)
