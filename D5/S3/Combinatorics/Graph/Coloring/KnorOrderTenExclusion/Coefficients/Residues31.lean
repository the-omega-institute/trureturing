/- GID: D5/S3/Combinatorics/Graph/Coloring/KnorOrderTenExclusion/Coefficients/Residues31
   generality: G
   mirror-B: none(waiver:covered-by-knor-order-ten-exclusion-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/KnorOrderTenExclusion.survivor_fin14_colorable; instance=D5/S3/Combinatorics/Graph/Coloring/KnorOrderTenExclusion/Coefficients/Residues31.one31_valid
   digest: Check the single-color coefficients for rules 31. -/

import D5.S3.Combinatorics.Graph.Coloring.KnorOrderTenExclusion.CoefficientReplay

/-! Check the single-color coefficients for rules 31. -/

namespace D5.S3.Combinatorics.Graph.Coloring.Knor.Support
set_option maxHeartbeats 0
set_option maxRecDepth 32768
private def coefficientWeight (i : Fin 13) (a : F) : F :=
  if one31Exp i = 4 then (([967, 168, 757, 168, 967] : List Nat)[a.val]?.getD 0 : F)
  else (([412, 967, 84, 925, 42, 597] : List Nat)[a.val]?.getD 0 : F)

private theorem coefficientWeight_spec :
    ∀ i, ∀ a ∈ grid one31Exp i, coefficientWeight i a = (gridDenominator (grid one31Exp i) a)⁻¹ :=
  by decide +kernel

private def adjList : Fin 13 → List (Fin 13) :=
  ![[1, 2, 3, 7, 9, 11, 12], [0, 2, 3, 7, 8, 10, 11], [0, 1, 3, 7, 8, 9, 10, 12], [0, 1, 2, 4, 6, 7, 10, 11, 12], [3, 5, 6, 8, 9, 11, 12], [4, 6, 7, 8, 9, 10, 12], [3, 4, 5, 7, 8, 9, 10, 11], [0, 1, 2, 3, 5, 6, 8, 10, 11, 12], [1, 2, 4, 5, 6, 7, 9, 10, 11, 12], [0, 2, 4, 5, 6, 8, 10, 11, 12], [1, 2, 3, 5, 6, 7, 8, 9, 11, 12], [0, 1, 3, 4, 6, 7, 8, 9, 10, 12], [0, 2, 3, 4, 5, 7, 8, 9, 10, 11]]

private def upperList : Fin 13 → List (Fin 13) :=
  ![[1, 2, 3, 7, 9, 11, 12], [2, 3, 7, 8, 10, 11], [3, 7, 8, 9, 10, 12], [4, 6, 7, 10, 11, 12], [5, 6, 8, 9, 11, 12], [6, 7, 8, 9, 10, 12], [7, 8, 9, 10, 11], [8, 10, 11, 12], [9, 10, 11, 12], [10, 11, 12], [11, 12], [12], []]

private def colorList (i : Fin 13) : List F :=
  if one31Exp i = 4 then [0, 1, 2, 3, 4] else [0, 1, 2, 3, 4, 5]

private theorem colorList_spec : ∀ i (a : F), a ∈ colorList i ↔ a ∈ grid one31Exp i :=
  by decide +kernel

private theorem one31_coeff : verifyCoefficient oneResidual0Graph (grid one31Exp) = (1007 : F) := by
  rw [verifyCoefficient_eq_scoredGrid _ _ adjList upperList colorList
    (by decide +kernel) colorList_spec (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) _ coefficientWeight_spec]
  decide +kernel
theorem one31_valid : one31.Valid := by
  apply rule_valid one31 oneResidual0 oneResidual0Graph one31Exp oneResidual0_injective (by decide)
    oneResidual0_adj (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  rw [one31_coeff]
  decide
end D5.S3.Combinatorics.Graph.Coloring.Knor.Support
