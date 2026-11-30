/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9FourteenPureOrbitDistance3
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Verify the cover of normalized supports at exceptional distance 3. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureOrbitChecks

/-! Kernel-checked orbit coverage and obstructions for this exceptional distance. -/

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenPureOrbitCover

open Q9FourteenPureOrbitData

set_option maxHeartbeats 0
set_option maxRecDepth 12000

theorem cover_6 (g : Fin 16) : slice coverBlock 6 g = true := by
  fin_cases g <;> decide +kernel

theorem witnesses_6 (g : Fin 16) : slice witnessBlock 6 g = true := by
  fin_cases g <;> decide +kernel

theorem references_6 : ((references 6).toList.all (refCode 6)) = true := by
  decide +kernel

theorem cover_7 (g : Fin 16) : slice coverBlock 7 g = true := by
  fin_cases g <;> decide +kernel

theorem witnesses_7 (g : Fin 16) : slice witnessBlock 7 g = true := by
  fin_cases g <;> decide +kernel

theorem references_7 : ((references 7).toList.all (refCode 7)) = true := by
  decide +kernel

theorem cover_8 (g : Fin 16) : slice coverBlock 8 g = true := by
  fin_cases g <;> decide +kernel

theorem witnesses_8 (g : Fin 16) : slice witnessBlock 8 g = true := by
  fin_cases g <;> decide +kernel

theorem references_8 : ((references 8).toList.all (refCode 8)) = true := by
  decide +kernel

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenPureOrbitCover
