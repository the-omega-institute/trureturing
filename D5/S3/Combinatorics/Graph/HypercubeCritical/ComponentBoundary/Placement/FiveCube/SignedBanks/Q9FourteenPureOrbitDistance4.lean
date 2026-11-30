/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9FourteenPureOrbitDistance4
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Verify the cover of normalized supports at exceptional distance 4. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureOrbitChecks

/-! Kernel-checked orbit coverage and obstructions for this exceptional distance. -/

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenPureOrbitCover

open Q9FourteenPureOrbitData

set_option maxHeartbeats 0
set_option maxRecDepth 12000

theorem cover_9 (g : Fin 16) : slice coverBlock 9 g = true := by
  fin_cases g <;> decide +kernel

theorem witnesses_9 (g : Fin 16) : slice witnessBlock 9 g = true := by
  fin_cases g <;> decide +kernel

theorem references_9 : ((references 9).toList.all (refCode 9)) = true := by
  decide +kernel

theorem cover_10 (g : Fin 16) : slice coverBlock 10 g = true := by
  fin_cases g <;> decide +kernel

theorem witnesses_10 (g : Fin 16) : slice witnessBlock 10 g = true := by
  fin_cases g <;> decide +kernel

theorem references_10 : ((references 10).toList.all (refCode 10)) = true := by
  decide +kernel

theorem cover_11 (g : Fin 16) : slice coverBlock 11 g = true := by
  fin_cases g <;> decide +kernel

theorem witnesses_11 (g : Fin 16) : slice witnessBlock 11 g = true := by
  fin_cases g <;> decide +kernel

theorem references_11 : ((references 11).toList.all (refCode 11)) = true := by
  decide +kernel

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenPureOrbitCover
