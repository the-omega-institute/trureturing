/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/Orbit4StrictAt600To672
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Join consecutive strict four-core score intervals from 600 through 671. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From0600.Orbit4At600N12
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From0600.Orbit4At612N12
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From0600.Orbit4At624N12
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From0600.Orbit4At636N12
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From0600.Orbit4At648N12
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From0600.Orbit4At660N12

open MostafaFourCore

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem fourCoreBlock600 :
    ScoresOnRange 4 MostafaK4Gap.exportedKeys4 600 72 :=
  scoresOnRange_append (start := 600) (a := 12) (b := 60) mostafaFourCoreSlice600 <|
  scoresOnRange_append (start := 612) (a := 12) (b := 48) mostafaFourCoreSlice612 <|
  scoresOnRange_append (start := 624) (a := 12) (b := 36) mostafaFourCoreSlice624 <|
  scoresOnRange_append (start := 636) (a := 12) (b := 24) mostafaFourCoreSlice636 <|
  scoresOnRange_append (start := 648) (a := 12) (b := 12) mostafaFourCoreSlice648 <|
  mostafaFourCoreSlice660

macro "mostafaFourCoreBlock600" : term => `(fourCoreBlock600)
