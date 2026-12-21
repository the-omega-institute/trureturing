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

theorem prefix_strict : ScoresOn 4 (exportedKeys4.take 600) := by
  have h := scoresOn_append.mpr ⟨scores0, scores300⟩
  simpa only [List.drop_zero, ← List.take_add] using h

/-- The remaining tail of the ordered four-core list suffices for the
strict score inequality on every packed four-core representative. -/
theorem packed_scores4_of_tail (htail : ScoresOn 4 (exportedKeys4.drop 600)) :
    ScoresOn 4 packedInputKeys4 := by
  apply (scoresOn_perm exportedKeys4_perm_packedInputKeys4).mp
  have h := scoresOn_append.mpr ⟨prefix_strict, htail⟩
  rwa [List.take_append_drop] at h

end MostafaFourCore
