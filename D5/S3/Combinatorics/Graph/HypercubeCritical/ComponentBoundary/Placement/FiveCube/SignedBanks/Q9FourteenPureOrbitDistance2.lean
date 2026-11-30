/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9FourteenPureOrbitDistance2
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Verify the cover of normalized supports at exceptional distance 2. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureOrbitChecks

/-! Kernel-checked orbit coverage and obstructions for this exceptional distance. -/

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenPureOrbitCover

open Q9FourteenPureOrbitData

set_option maxHeartbeats 0
set_option maxRecDepth 12000

theorem cover_3 (g : Fin 16) : slice coverBlock 3 g = true := by
  fin_cases g <;> decide +kernel

theorem witnesses_3 (g : Fin 16) : slice witnessBlock 3 g = true := by
  fin_cases g <;> decide +kernel

theorem references_3 : ((references 3).toList.all (refCode 3)) = true := by
  decide +kernel

theorem cover_4 (g : Fin 16) : slice coverBlock 4 g = true := by
  fin_cases g <;> decide +kernel

theorem witnesses_4 (g : Fin 16) : slice witnessBlock 4 g = true := by
  fin_cases g <;> decide +kernel

theorem references_4 : ((references 4).toList.all (refCode 4)) = true := by
  decide +kernel

theorem cover_5 (g : Fin 16) : slice coverBlock 5 g = true := by
  fin_cases g <;> decide +kernel

theorem witnesses_5 (g : Fin 16) : slice witnessBlock 5 g = true := by
  fin_cases g <;> decide +kernel

theorem references_5 : ((references 5).toList.all (refCode 5)) = true := by
  decide +kernel

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenPureOrbitCover
