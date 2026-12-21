/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/Orbit4StrictAt816To888
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Join consecutive strict four-core score intervals from 816 through 887. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From0600.Orbit4At816N12Extra
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From0600.Orbit4At828N12
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From0600.Orbit4At840N12Extra
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From0600.Orbit4At852N12Extra
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From0600.Orbit4At864N12Extra
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.From0600.Orbit4At876N12Extra

open MostafaFourCore

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem fourCoreBlock816 :
    ScoresOnRange 4 MostafaK4Gap.exportedKeys4 816 72 :=
  scoresOnRange_append (start := 816) (a := 12) (b := 60) mostafaFourCoreSlice816 <|
  scoresOnRange_append (start := 828) (a := 12) (b := 48) mostafaFourCoreSlice828 <|
  scoresOnRange_append (start := 840) (a := 12) (b := 36) mostafaFourCoreSlice840 <|
  scoresOnRange_append (start := 852) (a := 12) (b := 24) mostafaFourCoreSlice852 <|
  scoresOnRange_append (start := 864) (a := 12) (b := 12) mostafaFourCoreSlice864 <|
  mostafaFourCoreSlice876

macro "mostafaFourCoreBlock816" : term => `(fourCoreBlock816)
