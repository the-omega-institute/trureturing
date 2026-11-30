/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9FourteenPureOrbitDistance1
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Verify the cover of normalized supports at exceptional distance 1. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureOrbitChecks

/-! Kernel-checked orbit coverage and obstructions for this exceptional distance. -/

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenPureOrbitCover

open Q9FourteenPureOrbitData

set_option maxHeartbeats 0
set_option maxRecDepth 12000

theorem cover_0 (g : Fin 16) : slice coverBlock 0 g = true := by
  fin_cases g <;> decide +kernel

theorem witnesses_0 (g : Fin 16) : slice witnessBlock 0 g = true := by
  fin_cases g <;> decide +kernel

theorem references_0 : ((references 0).toList.all (refCode 0)) = true := by
  decide +kernel

theorem cover_1 (g : Fin 16) : slice coverBlock 1 g = true := by
  fin_cases g <;> decide +kernel

theorem witnesses_1 (g : Fin 16) : slice witnessBlock 1 g = true := by
  fin_cases g <;> decide +kernel

theorem references_1 : ((references 1).toList.all (refCode 1)) = true := by
  decide +kernel

theorem cover_2 (g : Fin 16) : slice coverBlock 2 g = true := by
  fin_cases g <;> decide +kernel

theorem witnesses_2 (g : Fin 16) : slice witnessBlock 2 g = true := by
  fin_cases g <;> decide +kernel

theorem references_2 : ((references 2).toList.all (refCode 2)) = true := by
  decide +kernel

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenPureOrbitCover
