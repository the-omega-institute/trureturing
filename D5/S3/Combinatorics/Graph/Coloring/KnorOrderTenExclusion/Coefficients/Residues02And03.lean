/- GID: D5/S3/Combinatorics/Graph/Coloring/KnorOrderTenExclusion/Coefficients/Residues02And03
   generality: G
   mirror-B: none(waiver:covered-by-knor-order-ten-exclusion-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/KnorOrderTenExclusion.survivor_fin14_colorable; instance=D5/S3/Combinatorics/Graph/Coloring/KnorOrderTenExclusion/Coefficients/Residues02And03.one2_valid
   digest: Check the single-color coefficients for rules 2 and 3. -/

import D5.S3.Combinatorics.Graph.Coloring.KnorOrderTenExclusion.CoefficientReplay

/-! Check the single-color coefficients for rules 2 and 3. -/

namespace D5.S3.Combinatorics.Graph.Coloring.Knor.Support
set_option maxHeartbeats 0
set_option maxRecDepth 32768
private def coefficientWeight2 (i : Fin 13) (a : F) : F :=
  if one2Exp i = 4 then (([967, 168, 757, 168, 967] : List Nat)[a.val]?.getD 0 : F)
  else (([412, 967, 84, 925, 42, 597] : List Nat)[a.val]?.getD 0 : F)

private theorem coefficientWeight_spec2 :
    ∀ i, ∀ a ∈ grid one2Exp i, coefficientWeight2 i a = (gridDenominator (grid one2Exp i) a)⁻¹ :=
  by decide +kernel

private def adjList2 : Fin 13 → List (Fin 13) :=
  ![[1, 2, 3, 7, 9, 11, 12], [0, 2, 3, 7, 8, 10, 11], [0, 1, 3, 7, 8, 9, 10, 12], [0, 1, 2, 4, 6, 7, 10, 11, 12], [3, 5, 6, 8, 9, 11, 12], [4, 6, 7, 8, 9, 10, 12], [3, 4, 5, 7, 8, 9, 10, 11], [0, 1, 2, 3, 5, 6, 8, 10, 11, 12], [1, 2, 4, 5, 6, 7, 9, 10, 11, 12], [0, 2, 4, 5, 6, 8, 10, 11, 12], [1, 2, 3, 5, 6, 7, 8, 9, 11, 12], [0, 1, 3, 4, 6, 7, 8, 9, 10, 12], [0, 2, 3, 4, 5, 7, 8, 9, 10, 11]]

private def upperList2 : Fin 13 → List (Fin 13) :=
  ![[1, 2, 3, 7, 9, 11, 12], [2, 3, 7, 8, 10, 11], [3, 7, 8, 9, 10, 12], [4, 6, 7, 10, 11, 12], [5, 6, 8, 9, 11, 12], [6, 7, 8, 9, 10, 12], [7, 8, 9, 10, 11], [8, 10, 11, 12], [9, 10, 11, 12], [10, 11, 12], [11, 12], [12], []]

private def colorList2 (i : Fin 13) : List F :=
  if one2Exp i = 4 then [0, 1, 2, 3, 4] else [0, 1, 2, 3, 4, 5]

private theorem colorList_spec2 : ∀ i (a : F), a ∈ colorList2 i ↔ a ∈ grid one2Exp i :=
  by decide +kernel

private theorem one2_coeff : verifyCoefficient oneResidual0Graph (grid one2Exp) = (909 : F) := by
  rw [verifyCoefficient_eq_scoredGrid _ _ adjList2 upperList2 colorList2
    (by decide +kernel) colorList_spec2 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) _ coefficientWeight_spec2]
  decide +kernel
theorem one2_valid : one2.Valid := by
  apply rule_valid one2 oneResidual0 oneResidual0Graph one2Exp oneResidual0_injective (by decide)
    oneResidual0_adj (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  rw [one2_coeff]
  decide
end D5.S3.Combinatorics.Graph.Coloring.Knor.Support

namespace D5.S3.Combinatorics.Graph.Coloring.Knor.Support
set_option maxHeartbeats 0
set_option maxRecDepth 32768
private def coefficientWeight3 (i : Fin 13) (a : F) : F :=
  if one3Exp i = 4 then (([967, 168, 757, 168, 967] : List Nat)[a.val]?.getD 0 : F)
  else (([412, 967, 84, 925, 42, 597] : List Nat)[a.val]?.getD 0 : F)

private theorem coefficientWeight_spec3 :
    ∀ i, ∀ a ∈ grid one3Exp i, coefficientWeight3 i a = (gridDenominator (grid one3Exp i) a)⁻¹ :=
  by decide +kernel

private def adjList3 : Fin 13 → List (Fin 13) :=
  ![[1, 2, 3, 7, 9, 11, 12], [0, 2, 3, 7, 8, 10, 11], [0, 1, 3, 7, 8, 9, 10, 12], [0, 1, 2, 4, 6, 7, 10, 11, 12], [3, 5, 6, 8, 9, 11, 12], [4, 6, 7, 8, 9, 10, 12], [3, 4, 5, 7, 8, 9, 10, 11], [0, 1, 2, 3, 5, 6, 8, 10, 11, 12], [1, 2, 4, 5, 6, 7, 9, 10, 11, 12], [0, 2, 4, 5, 6, 8, 10, 11, 12], [1, 2, 3, 5, 6, 7, 8, 9, 11, 12], [0, 1, 3, 4, 6, 7, 8, 9, 10, 12], [0, 2, 3, 4, 5, 7, 8, 9, 10, 11]]

private def upperList3 : Fin 13 → List (Fin 13) :=
  ![[1, 2, 3, 7, 9, 11, 12], [2, 3, 7, 8, 10, 11], [3, 7, 8, 9, 10, 12], [4, 6, 7, 10, 11, 12], [5, 6, 8, 9, 11, 12], [6, 7, 8, 9, 10, 12], [7, 8, 9, 10, 11], [8, 10, 11, 12], [9, 10, 11, 12], [10, 11, 12], [11, 12], [12], []]

private def colorList3 (i : Fin 13) : List F :=
  if one3Exp i = 4 then [0, 1, 2, 3, 4] else [0, 1, 2, 3, 4, 5]

private theorem colorList_spec3 : ∀ i (a : F), a ∈ colorList3 i ↔ a ∈ grid one3Exp i :=
  by decide +kernel

private theorem one3_coeff : verifyCoefficient oneResidual0Graph (grid one3Exp) = (30 : F) := by
  rw [verifyCoefficient_eq_scoredGrid _ _ adjList3 upperList3 colorList3
    (by decide +kernel) colorList_spec3 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) _ coefficientWeight_spec3]
  decide +kernel
theorem one3_valid : one3.Valid := by
  apply rule_valid one3 oneResidual0 oneResidual0Graph one3Exp oneResidual0_injective (by decide)
    oneResidual0_adj (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  rw [one3_coeff]
  decide
end D5.S3.Combinatorics.Graph.Coloring.Knor.Support
