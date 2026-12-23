/- GID: D5/S3/Combinatorics/Graph/Coloring/KnorOrderTenExclusion/Coefficients/Residues04And06
   generality: G
   mirror-B: none(waiver:covered-by-knor-order-ten-exclusion-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/KnorOrderTenExclusion.survivor_fin14_colorable; instance=D5/S3/Combinatorics/Graph/Coloring/KnorOrderTenExclusion/Coefficients/Residues04And06.one4_valid
   digest: Check the single-color coefficients for rules 4 and 6. -/

import D5.S3.Combinatorics.Graph.Coloring.KnorOrderTenExclusion.CoefficientReplay

/-! Check the single-color coefficients for rules 4 and 6. -/

namespace D5.S3.Combinatorics.Graph.Coloring.Knor.Support
set_option maxHeartbeats 0
set_option maxRecDepth 32768
private def coefficientWeight4 (i : Fin 13) (a : F) : F :=
  if one4Exp i = 4 then (([967, 168, 757, 168, 967] : List Nat)[a.val]?.getD 0 : F)
  else (([412, 967, 84, 925, 42, 597] : List Nat)[a.val]?.getD 0 : F)

private theorem coefficientWeight_spec4 :
    ∀ i, ∀ a ∈ grid one4Exp i, coefficientWeight4 i a = (gridDenominator (grid one4Exp i) a)⁻¹ :=
  by decide +kernel

private def adjList4 : Fin 13 → List (Fin 13) :=
  ![[1, 2, 3, 7, 9, 11, 12], [0, 2, 3, 7, 8, 10, 11], [0, 1, 3, 7, 8, 9, 10, 12], [0, 1, 2, 4, 6, 7, 10, 11, 12], [3, 5, 6, 8, 9, 11, 12], [4, 6, 7, 8, 9, 10, 12], [3, 4, 5, 7, 8, 9, 10, 11], [0, 1, 2, 3, 5, 6, 8, 10, 11, 12], [1, 2, 4, 5, 6, 7, 9, 10, 11, 12], [0, 2, 4, 5, 6, 8, 10, 11, 12], [1, 2, 3, 5, 6, 7, 8, 9, 11, 12], [0, 1, 3, 4, 6, 7, 8, 9, 10, 12], [0, 2, 3, 4, 5, 7, 8, 9, 10, 11]]

private def upperList4 : Fin 13 → List (Fin 13) :=
  ![[1, 2, 3, 7, 9, 11, 12], [2, 3, 7, 8, 10, 11], [3, 7, 8, 9, 10, 12], [4, 6, 7, 10, 11, 12], [5, 6, 8, 9, 11, 12], [6, 7, 8, 9, 10, 12], [7, 8, 9, 10, 11], [8, 10, 11, 12], [9, 10, 11, 12], [10, 11, 12], [11, 12], [12], []]

private def colorList4 (i : Fin 13) : List F :=
  if one4Exp i = 4 then [0, 1, 2, 3, 4] else [0, 1, 2, 3, 4, 5]

private theorem colorList_spec4 : ∀ i (a : F), a ∈ colorList4 i ↔ a ∈ grid one4Exp i :=
  by decide +kernel

private theorem one4_coeff : verifyCoefficient oneResidual0Graph (grid one4Exp) = (985 : F) := by
  rw [verifyCoefficient_eq_scoredGrid _ _ adjList4 upperList4 colorList4
    (by decide +kernel) colorList_spec4 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) _ coefficientWeight_spec4]
  decide +kernel
theorem one4_valid : one4.Valid := by
  apply rule_valid one4 oneResidual0 oneResidual0Graph one4Exp oneResidual0_injective (by decide)
    oneResidual0_adj (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  rw [one4_coeff]
  decide
end D5.S3.Combinatorics.Graph.Coloring.Knor.Support

namespace D5.S3.Combinatorics.Graph.Coloring.Knor.Support
set_option maxHeartbeats 0
set_option maxRecDepth 32768
private def coefficientWeight6 (i : Fin 13) (a : F) : F :=
  if one6Exp i = 4 then (([967, 168, 757, 168, 967] : List Nat)[a.val]?.getD 0 : F)
  else (([412, 967, 84, 925, 42, 597] : List Nat)[a.val]?.getD 0 : F)

private theorem coefficientWeight_spec6 :
    ∀ i, ∀ a ∈ grid one6Exp i, coefficientWeight6 i a = (gridDenominator (grid one6Exp i) a)⁻¹ :=
  by decide +kernel

private def adjList6 : Fin 13 → List (Fin 13) :=
  ![[1, 2, 3, 7, 9, 11, 12], [0, 2, 3, 7, 8, 10, 11], [0, 1, 3, 7, 8, 9, 10, 12], [0, 1, 2, 4, 6, 7, 10, 11, 12], [3, 5, 6, 8, 9, 11, 12], [4, 6, 7, 8, 9, 10, 12], [3, 4, 5, 7, 8, 9, 10, 11], [0, 1, 2, 3, 5, 6, 8, 10, 11, 12], [1, 2, 4, 5, 6, 7, 9, 10, 11, 12], [0, 2, 4, 5, 6, 8, 10, 11, 12], [1, 2, 3, 5, 6, 7, 8, 9, 11, 12], [0, 1, 3, 4, 6, 7, 8, 9, 10, 12], [0, 2, 3, 4, 5, 7, 8, 9, 10, 11]]

private def upperList6 : Fin 13 → List (Fin 13) :=
  ![[1, 2, 3, 7, 9, 11, 12], [2, 3, 7, 8, 10, 11], [3, 7, 8, 9, 10, 12], [4, 6, 7, 10, 11, 12], [5, 6, 8, 9, 11, 12], [6, 7, 8, 9, 10, 12], [7, 8, 9, 10, 11], [8, 10, 11, 12], [9, 10, 11, 12], [10, 11, 12], [11, 12], [12], []]

private def colorList6 (i : Fin 13) : List F :=
  if one6Exp i = 4 then [0, 1, 2, 3, 4] else [0, 1, 2, 3, 4, 5]

private theorem colorList_spec6 : ∀ i (a : F), a ∈ colorList6 i ↔ a ∈ grid one6Exp i :=
  by decide +kernel

private theorem one6_coeff : verifyCoefficient oneResidual0Graph (grid one6Exp) = (100 : F) := by
  rw [verifyCoefficient_eq_scoredGrid _ _ adjList6 upperList6 colorList6
    (by decide +kernel) colorList_spec6 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) _ coefficientWeight_spec6]
  decide +kernel
theorem one6_valid : one6.Valid := by
  apply rule_valid one6 oneResidual0 oneResidual0Graph one6Exp oneResidual0_injective (by decide)
    oneResidual0_adj (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  rw [one6_coeff]
  decide
end D5.S3.Combinatorics.Graph.Coloring.Knor.Support
