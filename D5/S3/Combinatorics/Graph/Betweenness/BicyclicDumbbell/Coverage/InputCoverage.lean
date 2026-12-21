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

theorem coverage4_input (c : Code 4 5) (hc : c ∈ residualCoreCover 4) :
    Covered packedInputKeys4 c :=
  explicitKeys4_eq_input ▸ coverage4 c hc

theorem coverage6_input (c : Code 6 7) (hc : c ∈ residualCoreCover 6) :
    Covered packedInputKeys6 c :=
  explicitKeys6_eq_input ▸ coverage6 c hc

end MostafaLeaf
