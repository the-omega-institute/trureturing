/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/FourCorePrefix
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/FourCorePrefix
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Combine strict four-core score intervals and transfer to the packed coverage list. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Through300.First300
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Through600.Next300

open MostafaLeaf MostafaSubdivision MostafaK4Gap MostafaFinal

namespace MostafaFourCore

macro "mostafaFourCorePrefixScores" : term =>
  `(show ScoresOn 4 (exportedKeys4.take 600) from by
      have h := scoresOn_append.mpr ⟨mostafaFourCoreFirst300, mostafaFourCoreNext300⟩
      simpa only [List.drop_zero, ← List.take_add] using h)

macro "mostafaFourCorePackedScores" tail:term : term =>
  `((scoresOn_perm exportedKeys4_perm_packedInputKeys4).mp
      (show ScoresOn 4 exportedKeys4 from by
        have h := scoresOn_append.mpr ⟨mostafaFourCorePrefixScores, $tail⟩
        simpa only [List.take_append_drop] using h))

end MostafaFourCore
