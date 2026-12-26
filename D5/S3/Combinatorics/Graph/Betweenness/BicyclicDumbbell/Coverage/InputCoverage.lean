/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/InputCoverage
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/ScoreTransfer
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Transfer residual coverage to the explicit packed key lists. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.KeyAudit4
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.KeyAudit6

open MostafaSubdivision

namespace MostafaLeaf

macro "replayMostafaCoverage4Input" : term =>
  `(show ∀ (c : Code 4 5), c ∈ residualCoreCover 4 → Covered packedInputKeys4 c from
    fun c hc =>
      (show explicitKeys4 = packedInputKeys4 from Eq.refl packedInputKeys4) ▸
        replayMostafaCoverage4 c hc
  )

macro "replayMostafaCoverage6Input" : term =>
  `(show ∀ (c : Code 6 7), c ∈ residualCoreCover 6 → Covered packedInputKeys6 c from
    fun c hc =>
      (show explicitKeys6 = packedInputKeys6 from Eq.refl packedInputKeys6) ▸
        replayMostafaCoverage6 c hc
  )

end MostafaLeaf
