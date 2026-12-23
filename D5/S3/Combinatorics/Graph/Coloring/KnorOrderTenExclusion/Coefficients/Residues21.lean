/- GID: D5/S3/Combinatorics/Graph/Coloring/KnorOrderTenExclusion/Coefficients/Residues21
   generality: G
   mirror-B: none(waiver:covered-by-knor-order-ten-exclusion-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/KnorOrderTenExclusion.survivor_fin14_colorable; instance=D5/S3/Combinatorics/Graph/Coloring/KnorOrderTenExclusion/Coefficients/Residues21.one21_valid
   digest: Check the single-color coefficients for rules 21. -/

import D5.S3.Combinatorics.Graph.Coloring.KnorOrderTenExclusion.CoefficientReplay

/-! Check the single-color coefficients for rules 21. -/

namespace D5.S3.Combinatorics.Graph.Coloring.Knor.Support
set_option maxHeartbeats 0
set_option maxRecDepth 32768
private theorem one21_coeff :
    verifyCoefficient oneResidual0Graph (grid one21Exp) = (985 : F) := by
  rw [verifyCoefficient_eq_singleCoefficient _ (by decide +kernel)]
  decide +kernel

theorem one21_valid : one21.Valid := by
  apply rule_valid one21 oneResidual0 oneResidual0Graph one21Exp oneResidual0_injective (by decide)
    oneResidual0_adj (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  rw [one21_coeff]
  decide
end D5.S3.Combinatorics.Graph.Coloring.Knor.Support
