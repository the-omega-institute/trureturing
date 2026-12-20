/- GID: D5/S3/Combinatorics/Graph/Coloring/KnorOrderTenExclusion/Coefficients/Residues00And01
   generality: G
   mirror-B: none(waiver:covered-by-knor-order-ten-exclusion-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/KnorOrderTenExclusion.survivor_fin14_colorable; instance=D5/S3/Combinatorics/Graph/Coloring/KnorOrderTenExclusion/Coefficients/Residues00And01.one0_valid
   digest: Check the single-color coefficients for rules 0 and 1. -/

import D5.S3.Combinatorics.Graph.Coloring.KnorOrderTenExclusion.CoefficientReplay

/-! Check the single-color coefficients for rules 0 and 1. -/

namespace D5.S3.Combinatorics.Graph.Coloring.Knor.Support
set_option maxHeartbeats 0
set_option maxRecDepth 32768
private def coefficientWeight0 (i : Fin 13) (a : F) : F :=
  if one0Exp i = 4 then (([967, 168, 757, 168, 967] : List Nat)[a.val]?.getD 0 : F)
  else (([412, 967, 84, 925, 42, 597] : List Nat)[a.val]?.getD 0 : F)

private theorem coefficientWeight_spec0 :
    ∀ i, ∀ a ∈ grid one0Exp i, coefficientWeight0 i a = (gridDenominator (grid one0Exp i) a)⁻¹ :=
  by decide +kernel

private def adjList0 : Fin 13 → List (Fin 13) :=
  ![[1, 2, 3, 7, 9, 11, 12], [0, 2, 3, 7, 8, 10, 11], [0, 1, 3, 7, 8, 9, 10, 12], [0, 1, 2, 4, 6, 7, 10, 11, 12], [3, 5, 6, 8, 9, 11, 12], [4, 6, 7, 8, 9, 10, 12], [3, 4, 5, 7, 8, 9, 10, 11], [0, 1, 2, 3, 5, 6, 8, 10, 11, 12], [1, 2, 4, 5, 6, 7, 9, 10, 11, 12], [0, 2, 4, 5, 6, 8, 10, 11, 12], [1, 2, 3, 5, 6, 7, 8, 9, 11, 12], [0, 1, 3, 4, 6, 7, 8, 9, 10, 12], [0, 2, 3, 4, 5, 7, 8, 9, 10, 11]]

private def upperList0 : Fin 13 → List (Fin 13) :=
  ![[1, 2, 3, 7, 9, 11, 12], [2, 3, 7, 8, 10, 11], [3, 7, 8, 9, 10, 12], [4, 6, 7, 10, 11, 12], [5, 6, 8, 9, 11, 12], [6, 7, 8, 9, 10, 12], [7, 8, 9, 10, 11], [8, 10, 11, 12], [9, 10, 11, 12], [10, 11, 12], [11, 12], [12], []]

private def colorList0 (i : Fin 13) : List F :=
  if one0Exp i = 4 then [0, 1, 2, 3, 4] else [0, 1, 2, 3, 4, 5]

private theorem colorList_spec0 : ∀ i (a : F), a ∈ colorList0 i ↔ a ∈ grid one0Exp i :=
  by decide +kernel

private theorem one0_coeff : verifyCoefficient oneResidual0Graph (grid one0Exp) = (979 : F) := by
  rw [verifyCoefficient_eq_scoredGrid _ _ adjList0 upperList0 colorList0
    (by decide +kernel) colorList_spec0 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) _ coefficientWeight_spec0]
  decide +kernel
theorem one0_valid : one0.Valid := by
  apply rule_valid one0 oneResidual0 oneResidual0Graph one0Exp oneResidual0_injective (by decide)
    oneResidual0_adj (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  rw [one0_coeff]
  decide
end D5.S3.Combinatorics.Graph.Coloring.Knor.Support

namespace D5.S3.Combinatorics.Graph.Coloring.Knor.Support
set_option maxHeartbeats 0
set_option maxRecDepth 32768
private def coefficientWeight1 (i : Fin 13) (a : F) : F :=
  if one1Exp i = 4 then (([967, 168, 757, 168, 967] : List Nat)[a.val]?.getD 0 : F)
  else (([412, 967, 84, 925, 42, 597] : List Nat)[a.val]?.getD 0 : F)

private theorem coefficientWeight_spec1 :
    ∀ i, ∀ a ∈ grid one1Exp i, coefficientWeight1 i a = (gridDenominator (grid one1Exp i) a)⁻¹ :=
  by decide +kernel

private def adjList1 : Fin 13 → List (Fin 13) :=
  ![[1, 2, 3, 7, 9, 11, 12], [0, 2, 3, 7, 8, 10, 11], [0, 1, 3, 7, 8, 9, 10, 12], [0, 1, 2, 4, 6, 7, 10, 11, 12], [3, 5, 6, 8, 9, 11, 12], [4, 6, 7, 8, 9, 10, 12], [3, 4, 5, 7, 8, 9, 10, 11], [0, 1, 2, 3, 5, 6, 8, 10, 11, 12], [1, 2, 4, 5, 6, 7, 9, 10, 11, 12], [0, 2, 4, 5, 6, 8, 10, 11, 12], [1, 2, 3, 5, 6, 7, 8, 9, 11, 12], [0, 1, 3, 4, 6, 7, 8, 9, 10, 12], [0, 2, 3, 4, 5, 7, 8, 9, 10, 11]]

private def upperList1 : Fin 13 → List (Fin 13) :=
  ![[1, 2, 3, 7, 9, 11, 12], [2, 3, 7, 8, 10, 11], [3, 7, 8, 9, 10, 12], [4, 6, 7, 10, 11, 12], [5, 6, 8, 9, 11, 12], [6, 7, 8, 9, 10, 12], [7, 8, 9, 10, 11], [8, 10, 11, 12], [9, 10, 11, 12], [10, 11, 12], [11, 12], [12], []]

private def colorList1 (i : Fin 13) : List F :=
  if one1Exp i = 4 then [0, 1, 2, 3, 4] else [0, 1, 2, 3, 4, 5]

private theorem colorList_spec1 : ∀ i (a : F), a ∈ colorList1 i ↔ a ∈ grid one1Exp i :=
  by decide +kernel

private theorem one1_coeff : verifyCoefficient oneResidual0Graph (grid one1Exp) = (60 : F) := by
  rw [verifyCoefficient_eq_scoredGrid _ _ adjList1 upperList1 colorList1
    (by decide +kernel) colorList_spec1 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) _ coefficientWeight_spec1]
  decide +kernel
theorem one1_valid : one1.Valid := by
  apply rule_valid one1 oneResidual0 oneResidual0Graph one1Exp oneResidual0_injective (by decide)
    oneResidual0_adj (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  rw [one1_coeff]
  decide
end D5.S3.Combinatorics.Graph.Coloring.Knor.Support
