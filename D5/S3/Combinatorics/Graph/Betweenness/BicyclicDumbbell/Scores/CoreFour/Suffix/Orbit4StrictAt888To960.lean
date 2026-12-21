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

namespace Orbit4StrictAt888To960

set_option maxRecDepth 40000
set_option maxHeartbeats 0

theorem strictBlock :
    ScoresOnRange 4 MostafaK4Gap.exportedKeys4 888 72 :=
  (scoresOnRange_append Orbit4At888N12Extra.slice888 (scoresOnRange_append Orbit4At900N12Extra.slice900 (scoresOnRange_append Orbit4At912N12Extra.slice912 (scoresOnRange_append Orbit4At924N12Extra.slice924 (scoresOnRange_append Orbit4At936N12Extra.slice936 Orbit4At948N12Extra.slice948)))))

end Orbit4StrictAt888To960
