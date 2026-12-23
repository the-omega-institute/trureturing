/- GID: D5/S3/Combinatorics/Graph/Coloring/KnorOrderTenExclusion/Coefficients/Residues27And28
   generality: G
   mirror-B: none(waiver:covered-by-knor-order-ten-exclusion-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/KnorOrderTenExclusion.survivor_fin14_colorable; instance=D5/S3/Combinatorics/Graph/Coloring/KnorOrderTenExclusion/Coefficients/Residues27And28.one27_valid
   digest: Check the single-color coefficients for rules 27 and 28. -/

import D5.S3.Combinatorics.Graph.Coloring.KnorOrderTenExclusion.CoefficientReplay

/-! Check the single-color coefficients for rules 27 and 28. -/

namespace D5.S3.Combinatorics.Graph.Coloring.Knor.Support
set_option maxHeartbeats 0
set_option maxRecDepth 32768
private def coefficientWeight27 (i : Fin 13) (a : F) : F :=
  if one27Exp i = 4 then (([967, 168, 757, 168, 967] : List Nat)[a.val]?.getD 0 : F)
  else (([412, 967, 84, 925, 42, 597] : List Nat)[a.val]?.getD 0 : F)

private theorem coefficientWeight_spec27 :
    ∀ i, ∀ a ∈ grid one27Exp i, coefficientWeight27 i a = (gridDenominator (grid one27Exp i) a)⁻¹ :=
  by decide +kernel

private def adjList27 : Fin 13 → List (Fin 13) :=
  ![[1, 2, 3, 7, 9, 11, 12], [0, 2, 3, 7, 8, 10, 11], [0, 1, 3, 7, 8, 9, 10, 12], [0, 1, 2, 4, 6, 7, 10, 11, 12], [3, 5, 6, 8, 9, 11, 12], [4, 6, 7, 8, 9, 10, 12], [3, 4, 5, 7, 8, 9, 10, 11], [0, 1, 2, 3, 5, 6, 8, 10, 11, 12], [1, 2, 4, 5, 6, 7, 9, 10, 11, 12], [0, 2, 4, 5, 6, 8, 10, 11, 12], [1, 2, 3, 5, 6, 7, 8, 9, 11, 12], [0, 1, 3, 4, 6, 7, 8, 9, 10, 12], [0, 2, 3, 4, 5, 7, 8, 9, 10, 11]]

private def upperList27 : Fin 13 → List (Fin 13) :=
  ![[1, 2, 3, 7, 9, 11, 12], [2, 3, 7, 8, 10, 11], [3, 7, 8, 9, 10, 12], [4, 6, 7, 10, 11, 12], [5, 6, 8, 9, 11, 12], [6, 7, 8, 9, 10, 12], [7, 8, 9, 10, 11], [8, 10, 11, 12], [9, 10, 11, 12], [10, 11, 12], [11, 12], [12], []]

private def colorList27 (i : Fin 13) : List F :=
  if one27Exp i = 4 then [0, 1, 2, 3, 4] else [0, 1, 2, 3, 4, 5]

private theorem colorList_spec27 : ∀ i (a : F), a ∈ colorList27 i ↔ a ∈ grid one27Exp i :=
  by decide +kernel

private theorem one27_coeff : verifyCoefficient oneResidual0Graph (grid one27Exp) = (979 : F) := by
  rw [verifyCoefficient_eq_scoredGrid _ _ adjList27 upperList27 colorList27
    (by decide +kernel) colorList_spec27 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) _ coefficientWeight_spec27]
  decide +kernel
theorem one27_valid : one27.Valid := by
  apply rule_valid one27 oneResidual0 oneResidual0Graph one27Exp oneResidual0_injective (by decide)
    oneResidual0_adj (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  rw [one27_coeff]
  decide
end D5.S3.Combinatorics.Graph.Coloring.Knor.Support

namespace D5.S3.Combinatorics.Graph.Coloring.Knor.Support
set_option maxHeartbeats 0
set_option maxRecDepth 32768
private def coefficientWeight28 (i : Fin 13) (a : F) : F :=
  if one28Exp i = 4 then (([967, 168, 757, 168, 967] : List Nat)[a.val]?.getD 0 : F)
  else (([412, 967, 84, 925, 42, 597] : List Nat)[a.val]?.getD 0 : F)

private theorem coefficientWeight_spec28 :
    ∀ i, ∀ a ∈ grid one28Exp i, coefficientWeight28 i a = (gridDenominator (grid one28Exp i) a)⁻¹ :=
  by decide +kernel

private def adjList28 : Fin 13 → List (Fin 13) :=
  ![[1, 2, 3, 7, 9, 11, 12], [0, 2, 3, 7, 8, 10, 11], [0, 1, 3, 7, 8, 9, 10, 12], [0, 1, 2, 4, 6, 7, 10, 11, 12], [3, 5, 6, 8, 9, 11, 12], [4, 6, 7, 8, 9, 10, 12], [3, 4, 5, 7, 8, 9, 10, 11], [0, 1, 2, 3, 5, 6, 8, 10, 11, 12], [1, 2, 4, 5, 6, 7, 9, 10, 11, 12], [0, 2, 4, 5, 6, 8, 10, 11, 12], [1, 2, 3, 5, 6, 7, 8, 9, 11, 12], [0, 1, 3, 4, 6, 7, 8, 9, 10, 12], [0, 2, 3, 4, 5, 7, 8, 9, 10, 11]]

private def upperList28 : Fin 13 → List (Fin 13) :=
  ![[1, 2, 3, 7, 9, 11, 12], [2, 3, 7, 8, 10, 11], [3, 7, 8, 9, 10, 12], [4, 6, 7, 10, 11, 12], [5, 6, 8, 9, 11, 12], [6, 7, 8, 9, 10, 12], [7, 8, 9, 10, 11], [8, 10, 11, 12], [9, 10, 11, 12], [10, 11, 12], [11, 12], [12], []]

private def colorList28 (i : Fin 13) : List F :=
  if one28Exp i = 4 then [0, 1, 2, 3, 4] else [0, 1, 2, 3, 4, 5]

private theorem colorList_spec28 : ∀ i (a : F), a ∈ colorList28 i ↔ a ∈ grid one28Exp i :=
  by decide +kernel

private theorem one28_coeff : verifyCoefficient oneResidual0Graph (grid one28Exp) = (8 : F) := by
  rw [verifyCoefficient_eq_scoredGrid _ _ adjList28 upperList28 colorList28
    (by decide +kernel) colorList_spec28 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) _ coefficientWeight_spec28]
  decide +kernel
theorem one28_valid : one28.Valid := by
  apply rule_valid one28 oneResidual0 oneResidual0Graph one28Exp oneResidual0_injective (by decide)
    oneResidual0_adj (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  rw [one28_coeff]
  decide
end D5.S3.Combinatorics.Graph.Coloring.Knor.Support
