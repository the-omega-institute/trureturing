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

namespace Orbit4StrictAt600To672

set_option maxRecDepth 40000
set_option maxHeartbeats 0

theorem strictBlock :
    ScoresOnRange 4 MostafaK4Gap.exportedKeys4 600 72 :=
  (scoresOnRange_append Orbit4At600N12.slice600 (scoresOnRange_append Orbit4At612N12.slice612 (scoresOnRange_append Orbit4At624N12.slice624 (scoresOnRange_append Orbit4At636N12.slice636 (scoresOnRange_append Orbit4At648N12.slice648 Orbit4At660N12.slice660)))))

end Orbit4StrictAt600To672
