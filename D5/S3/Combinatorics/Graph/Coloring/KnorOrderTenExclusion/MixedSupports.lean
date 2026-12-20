/- GID: D5/S3/Combinatorics/Graph/Coloring/KnorOrderTenExclusion/MixedSupports
   generality: G
   mirror-B: none(waiver:covered-by-knor-order-ten-exclusion-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/KnorOrderTenExclusion.survivor_fin14_colorable; instance=D5/S3/Combinatorics/Graph/Coloring/KnorOrderTenExclusion/MixedSupports.survivor_color_or_small_support_shape
   digest: Color six-lists or constrain the shape of the smaller support. -/

import D5.S3.Combinatorics.Graph.Coloring.KnorOrderTenExclusion.Support
import D5.S3.Combinatorics.Graph.Coloring.KnorOrderTenExclusion.SupportTables

/-! Color six-lists or constrain the shape of the smaller support. -/

namespace D5.S3.Combinatorics.Graph.Coloring.Knor.Support
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 32768
private def residual0 : Fin 11 → V := ![6, 14, 7, 1, 9, 13, 10, 4, 12, 11, 3]
private def residual0Bits : Fin 11 → Nat := ![870, 1509, 1835, 1748, 1512, 1879, 1979, 1882, 1783, 1517, 1022]
private def residual0Graph := matrixGraph residual0Bits (by decide) (by decide)
instance : DecidableRel residual0Graph.Adj := inferInstanceAs (DecidableRel (matrixGraph ..).Adj)
private theorem residual0_injective : Function.Injective residual0 := by decide +kernel
private theorem residual0_adj : ∀ i j, residual0Graph.Adj i j ↔ G.Adj (residual0 i) (residual0 j) := by decide +kernel
private def residual1 : Fin 11 → V := ![6, 14, 8, 7, 9, 0, 13, 10, 4, 11, 3]
private def residual1Bits : Fin 11 → Nat := ![718, 1485, 1867, 1639, 1504, 984, 1727, 1907, 1718, 1517, 990]
private def residual1Graph := matrixGraph residual1Bits (by decide) (by decide)
instance : DecidableRel residual1Graph.Adj := inferInstanceAs (DecidableRel (matrixGraph ..).Adj)
private theorem residual1_injective : Function.Injective residual1 := by decide +kernel
private theorem residual1_adj : ∀ i j, residual1Graph.Adj i j ↔ G.Adj (residual1 i) (residual1 j) := by decide +kernel
private def residual2 : Fin 11 → V := ![6, 14, 9, 1, 0, 13, 7, 4, 12, 11, 3]
private def residual2Bits : Fin 11 → Nat := ![866, 1505, 1464, 1748, 1004, 1879, 1851, 1822, 1783, 1529, 1006]
private def residual2Graph := matrixGraph residual2Bits (by decide) (by decide)
instance : DecidableRel residual2Graph.Adj := inferInstanceAs (DecidableRel (matrixGraph ..).Adj)
private theorem residual2_injective : Function.Injective residual2 := by decide +kernel
private theorem residual2_adj : ∀ i j, residual2Graph.Adj i j ↔ G.Adj (residual2 i) (residual2 j) := by decide +kernel
private def residual3 : Fin 11 → V := ![8, 6, 7, 1, 9, 13, 10, 4, 12, 11, 3]
private def residual3Bits : Fin 11 → Nat := ![1702, 869, 1835, 1748, 1512, 1879, 1978, 1881, 1782, 1519, 1021]
private def residual3Graph := matrixGraph residual3Bits (by decide) (by decide)
instance : DecidableRel residual3Graph.Adj := inferInstanceAs (DecidableRel (matrixGraph ..).Adj)
private theorem residual3_injective : Function.Injective residual3 := by decide +kernel
private theorem residual3_adj : ∀ i j, residual3Graph.Adj i j ↔ G.Adj (residual3 i) (residual3 j) := by decide +kernel
private def residual4 : Fin 11 → V := ![8, 14, 7, 1, 9, 13, 0, 10, 4, 12, 11]
private def residual4Bits : Fin 11 → Nat := ![1318, 933, 1643, 1492, 1000, 1751, 1980, 1914, 1755, 1526, 1005]
private def residual4Graph := matrixGraph residual4Bits (by decide) (by decide)
instance : DecidableRel residual4Graph.Adj := inferInstanceAs (DecidableRel (matrixGraph ..).Adj)
private theorem residual4_injective : Function.Injective residual4 := by decide +kernel
private theorem residual4_adj : ∀ i j, residual4Graph.Adj i j ↔ G.Adj (residual4 i) (residual4 j) := by decide +kernel
private def residual5 : Fin 11 → V := ![8, 14, 7, 1, 9, 13, 10, 4, 12, 11, 3]
private def residual5Bits : Fin 11 → Nat := ![1702, 1509, 1835, 1748, 1512, 1879, 1978, 1883, 1782, 1517, 1023]
private def residual5Graph := matrixGraph residual5Bits (by decide) (by decide)
instance : DecidableRel residual5Graph.Adj := inferInstanceAs (DecidableRel (matrixGraph ..).Adj)
private theorem residual5_injective : Function.Injective residual5 := by decide +kernel
private theorem residual5_adj : ∀ i j, residual5Graph.Adj i j ↔ G.Adj (residual5 i) (residual5 j) := by decide +kernel
private def residual6 : Fin 11 → V := ![8, 14, 7, 9, 0, 13, 10, 4, 12, 11, 3]
private def residual6Bits : Fin 11 → Nat := ![1702, 1509, 1843, 1520, 1004, 1887, 1978, 1883, 1790, 1525, 1007]
private def residual6Graph := matrixGraph residual6Bits (by decide) (by decide)
instance : DecidableRel residual6Graph.Adj := inferInstanceAs (DecidableRel (matrixGraph ..).Adj)
private theorem residual6_injective : Function.Injective residual6 := by decide +kernel
private theorem residual6_adj : ∀ i j, residual6Graph.Adj i j ↔ G.Adj (residual6 i) (residual6 j) := by decide +kernel
private def residual7 : Fin 11 → V := ![8, 14, 9, 1, 0, 10, 13, 7, 12, 11, 3]
private def residual7Bits : Fin 11 → Nat := ![1730, 1505, 1400, 1716, 1004, 1886, 1975, 1883, 1782, 1529, 1007]
private def residual7Graph := matrixGraph residual7Bits (by decide) (by decide)
instance : DecidableRel residual7Graph.Adj := inferInstanceAs (DecidableRel (matrixGraph ..).Adj)
private theorem residual7_injective : Function.Injective residual7 := by decide +kernel
private theorem residual7_adj : ∀ i j, residual7Graph.Adj i j ↔ G.Adj (residual7 i) (residual7 j) := by decide +kernel
private def residual8 : Fin 11 → V := ![9, 1, 8, 7, 14, 6, 13, 10, 4, 12, 11]
private def residual8Bits : Fin 11 → Nat := ![962, 1417, 1400, 1654, 1004, 1756, 1725, 1907, 1687, 1529, 1006]
private def residual8Graph := matrixGraph residual8Bits (by decide) (by decide)
instance : DecidableRel residual8Graph.Adj := inferInstanceAs (DecidableRel (matrixGraph ..).Adj)
private theorem residual8_injective : Function.Injective residual8 := by decide +kernel
private theorem residual8_adj : ∀ i j, residual8Graph.Adj i j ↔ G.Adj (residual8 i) (residual8 j) := by decide +kernel
private def mixed0 : Rule := ⟨36, 1280, 2048, 12424⟩
private def mixed0Exp : Fin 11 → Nat := ![3, 3, 3, 3, 3, 4, 4, 3, 4, 5, 4]
private theorem mixed0_coeff : verifyCoefficient residual2Graph (grid mixed0Exp) = (1 : F) := by decide +kernel
private theorem mixed0_valid : mixed0.Valid := by
  apply rule_valid mixed0 residual2 residual2Graph mixed0Exp residual2_injective (by decide)
    residual2_adj (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  rw [mixed0_coeff]
  decide
private def mixed1 : Rule := ⟨36, 9, 0, 21824⟩
private def mixed1Exp : Fin 11 → Nat := ![3, 3, 4, 3, 4, 4, 3, 4, 3, 4, 3]
private theorem mixed1_coeff : verifyCoefficient residual8Graph (grid mixed1Exp) = (17 : F) := by decide +kernel
private theorem mixed1_valid : mixed1.Valid := by
  apply rule_valid mixed1 residual8 residual8Graph mixed1Exp residual8_injective (by decide)
    residual8_adj (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  rw [mixed1_coeff]
  decide
private def mixed2 : Rule := ⟨36, 9, 0, 17490⟩
private def mixed2Exp : Fin 11 → Nat := ![3, 4, 3, 3, 4, 4, 3, 4, 4, 3, 3]
private theorem mixed2_coeff : verifyCoefficient residual8Graph (grid mixed2Exp) = (2 : F) := by decide +kernel
private theorem mixed2_valid : mixed2.Valid := by
  apply rule_valid mixed2 residual8 residual8Graph mixed2Exp residual8_injective (by decide)
    residual8_adj (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  rw [mixed2_coeff]
  decide
private def mixed3 : Rule := ⟨36, 72, 0, 21523⟩
private def mixed3Exp : Fin 11 → Nat := ![3, 4, 3, 4, 3, 3, 4, 4, 4, 4, 3]
private theorem mixed3_coeff : verifyCoefficient residual4Graph (grid mixed3Exp) = (999 : F) := by decide +kernel
private theorem mixed3_valid : mixed3.Valid := by
  apply rule_valid mixed3 residual4 residual4Graph mixed3Exp residual4_injective (by decide)
    residual4_adj (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  rw [mixed3_coeff]
  decide
private def mixed4 : Rule := ⟨36, 72, 0, 3603⟩
private def mixed4Exp : Fin 11 → Nat := ![3, 3, 3, 4, 4, 3, 4, 4, 4, 3, 4]
private theorem mixed4_coeff : verifyCoefficient residual4Graph (grid mixed4Exp) = (18 : F) := by decide +kernel
private theorem mixed4_valid : mixed4.Valid := by
  apply rule_valid mixed4 residual4 residual4Graph mixed4Exp residual4_injective (by decide)
    residual4_adj (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  rw [mixed4_coeff]
  decide
private def mixed5 : Rule := ⟨36, 9, 4096, 24768⟩
private def mixed5Exp : Fin 11 → Nat := ![3, 3, 3, 4, 4, 4, 4, 3, 2, 5, 3]
private theorem mixed5_coeff : verifyCoefficient residual8Graph (grid mixed5Exp) = (17 : F) := by decide +kernel
private theorem mixed5_valid : mixed5.Valid := by
  apply rule_valid mixed5 residual8 residual8Graph mixed5Exp residual8_injective (by decide)
    residual8_adj (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  rw [mixed5_coeff]
  decide
private def mixed6 : Rule := ⟨36, 72, 2, 17921⟩
private def mixed6Exp : Fin 11 → Nat := ![3, 4, 3, 5, 4, 3, 4, 4, 3, 3, 3]
private theorem mixed6_coeff : verifyCoefficient residual4Graph (grid mixed6Exp) = (12 : F) := by decide +kernel
private theorem mixed6_valid : mixed6.Valid := by
  apply rule_valid mixed6 residual4 residual4Graph mixed6Exp residual4_injective (by decide)
    residual4_adj (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  rw [mixed6_coeff]
  decide
private def mixed7 : Rule := ⟨36, 80, 16384, 8579⟩
private def mixed7Exp : Fin 11 → Nat := ![4, 5, 3, 4, 4, 3, 4, 4, 3, 3, 3]
private theorem mixed7_coeff : verifyCoefficient residual7Graph (grid mixed7Exp) = (15 : F) := by decide +kernel
private theorem mixed7_valid : mixed7.Valid := by
  apply rule_valid mixed7 residual7 residual7Graph mixed7Exp residual7_injective (by decide)
    residual7_adj (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  rw [mixed7_coeff]
  decide
private def mixed8 : Rule := ⟨36, 16385, 64, 6786⟩
private def mixed8Exp : Fin 11 → Nat := ![3, 5, 4, 4, 4, 3, 3, 3, 4, 4, 3]
private theorem mixed8_coeff : verifyCoefficient residual3Graph (grid mixed8Exp) = (3 : F) := by decide +kernel
private theorem mixed8_valid : mixed8.Valid := by
  apply rule_valid mixed8 residual3 residual3Graph mixed8Exp residual3_injective (by decide)
    residual3_adj (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  rw [mixed8_coeff]
  decide
private def mixed9 : Rule := ⟨36, 80, 0, 28811⟩
private def mixed9Exp : Fin 11 → Nat := ![3, 4, 3, 4, 4, 3, 4, 4, 4, 3, 4]
private theorem mixed9_coeff : verifyCoefficient residual7Graph (grid mixed9Exp) = (1003 : F) := by decide +kernel
private theorem mixed9_valid : mixed9.Valid := by
  apply rule_valid mixed9 residual7 residual7Graph mixed9Exp residual7_injective (by decide)
    residual7_adj (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  rw [mixed9_coeff]
  decide
private def mixed10 : Rule := ⟨36, 80, 2, 26760⟩
private def mixed10Exp : Fin 11 → Nat := ![3, 4, 3, 5, 3, 3, 4, 4, 3, 4, 4]
private theorem mixed10_coeff : verifyCoefficient residual7Graph (grid mixed10Exp) = (16 : F) := by decide +kernel
private theorem mixed10_valid : mixed10.Valid := by
  apply rule_valid mixed10 residual7 residual7Graph mixed10Exp residual7_injective (by decide)
    residual7_adj (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  rw [mixed10_coeff]
  decide
private def mixed11 : Rule := ⟨36, 80, 0, 30858⟩
private def mixed11Exp : Fin 11 → Nat := ![3, 4, 3, 4, 3, 3, 4, 4, 4, 4, 4]
private theorem mixed11_coeff : verifyCoefficient residual7Graph (grid mixed11Exp) = (24 : F) := by decide +kernel
private theorem mixed11_valid : mixed11.Valid := by
  apply rule_valid mixed11 residual7 residual7Graph mixed11Exp residual7_injective (by decide)
    residual7_adj (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  rw [mixed11_coeff]
  decide
private def mixed12 : Rule := ⟨36, 80, 16640, 8321⟩
private def mixed12Exp : Fin 11 → Nat := ![5, 5, 3, 3, 4, 3, 4, 4, 3, 3, 3]
private theorem mixed12_coeff : verifyCoefficient residual7Graph (grid mixed12Exp) = (12 : F) := by decide +kernel
private theorem mixed12_valid : mixed12.Valid := by
  apply rule_valid mixed12 residual7 residual7Graph mixed12Exp residual7_injective (by decide)
    residual7_adj (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  rw [mixed12_coeff]
  decide
private def mixed13 : Rule := ⟨36, 9, 0, 25538⟩
private def mixed13Exp : Fin 11 → Nat := ![4, 4, 4, 4, 4, 4, 4, 2, 3, 2, 3]
private theorem mixed13_coeff : verifyCoefficient residual8Graph (grid mixed13Exp) = (4 : F) := by decide +kernel
private theorem mixed13_valid : mixed13.Valid := by
  apply rule_valid mixed13 residual8 residual8Graph mixed13Exp residual8_injective (by decide)
    residual8_adj (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  rw [mixed13_coeff]
  decide
private def mixed14 : Rule := ⟨36, 72, 0, 19715⟩
private def mixed14Exp : Fin 11 → Nat := ![4, 4, 3, 4, 3, 3, 4, 4, 3, 3, 4]
private theorem mixed14_coeff : verifyCoefficient residual4Graph (grid mixed14Exp) = (8 : F) := by decide +kernel
private theorem mixed14_valid : mixed14.Valid := by
  apply rule_valid mixed14 residual4 residual4Graph mixed14Exp residual4_injective (by decide)
    residual4_adj (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  rw [mixed14_coeff]
  decide
private def mixed15 : Rule := ⟨36, 80, 0, 14859⟩
private def mixed15Exp : Fin 11 → Nat := ![3, 3, 4, 4, 4, 3, 4, 3, 4, 4, 4]
private theorem mixed15_coeff : verifyCoefficient residual7Graph (grid mixed15Exp) = (1003 : F) := by decide +kernel
private theorem mixed15_valid : mixed15.Valid := by
  apply rule_valid mixed15 residual7 residual7Graph mixed15Exp residual7_injective (by decide)
    residual7_adj (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  rw [mixed15_coeff]
  decide
private def mixed16 : Rule := ⟨36, 80, 0, 27018⟩
private def mixed16Exp : Fin 11 → Nat := ![4, 4, 3, 4, 3, 3, 4, 4, 3, 4, 4]
private theorem mixed16_coeff : verifyCoefficient residual7Graph (grid mixed16Exp) = (24 : F) := by decide +kernel
private theorem mixed16_valid : mixed16.Valid := by
  apply rule_valid mixed16 residual7 residual7Graph mixed16Exp residual7_injective (by decide)
    residual7_adj (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  rw [mixed16_coeff]
  decide
private def mixed17 : Rule := ⟨36, 80, 0, 31112⟩
private def mixed17Exp : Fin 11 → Nat := ![4, 4, 3, 3, 3, 3, 4, 4, 4, 4, 4]
private theorem mixed17_coeff : verifyCoefficient residual7Graph (grid mixed17Exp) = (24 : F) := by decide +kernel
private theorem mixed17_valid : mixed17.Valid := by
  apply rule_valid mixed17 residual7 residual7Graph mixed17Exp residual7_injective (by decide)
    residual7_adj (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  rw [mixed17_coeff]
  decide
private def mixed18 : Rule := ⟨36, 4098, 16704, 1024⟩
private def mixed18Exp : Fin 11 → Nat := ![5, 5, 5, 3, 3, 3, 3, 4, 3, 3, 2]
private theorem mixed18_coeff : verifyCoefficient residual1Graph (grid mixed18Exp) = (1005 : F) := by decide +kernel
private theorem mixed18_valid : mixed18.Valid := by
  apply rule_valid mixed18 residual1 residual1Graph mixed18Exp residual1_injective (by decide)
    residual1_adj (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  rw [mixed18_coeff]
  decide
private def mixed19 : Rule := ⟨36, 9, 16704, 8320⟩
private def mixed19Exp : Fin 11 → Nat := ![3, 3, 5, 4, 5, 5, 4, 3, 3, 0, 3]
private theorem mixed19_coeff : verifyCoefficient residual8Graph (grid mixed19Exp) = (2 : F) := by decide +kernel
private theorem mixed19_valid : mixed19.Valid := by
  apply rule_valid mixed19 residual8 residual8Graph mixed19Exp residual8_injective (by decide)
    residual8_adj (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  rw [mixed19_coeff]
  decide
private def mixed20 : Rule := ⟨36, 9, 4096, 17472⟩
private def mixed20Exp : Fin 11 → Nat := ![3, 3, 3, 3, 4, 4, 3, 4, 3, 5, 3]
private theorem mixed20_coeff : verifyCoefficient residual8Graph (grid mixed20Exp) = (15 : F) := by decide +kernel
private theorem mixed20_valid : mixed20.Valid := by
  apply rule_valid mixed20 residual8 residual8Graph mixed20Exp residual8_injective (by decide)
    residual8_adj (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  rw [mixed20_coeff]
  decide
private def mixed21 : Rule := ⟨36, 65, 16394, 1040⟩
private def mixed21Exp : Fin 11 → Nat := ![3, 5, 3, 5, 3, 3, 4, 4, 3, 3, 5]
private theorem mixed21_coeff : verifyCoefficient residual5Graph (grid mixed21Exp) = (6 : F) := by decide +kernel
private theorem mixed21_valid : mixed21.Valid := by
  apply rule_valid mixed21 residual5 residual5Graph mixed21Exp residual5_injective (by decide)
    residual5_adj (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  rw [mixed21_coeff]
  decide
private def mixed22 : Rule := ⟨36, 65, 10, 19472⟩
private def mixed22Exp : Fin 11 → Nat := ![3, 4, 3, 5, 3, 3, 4, 4, 3, 4, 5]
private theorem mixed22_coeff : verifyCoefficient residual5Graph (grid mixed22Exp) = (6 : F) := by decide +kernel
private theorem mixed22_valid : mixed22.Valid := by
  apply rule_valid mixed22 residual5 residual5Graph mixed22Exp residual5_injective (by decide)
    residual5_adj (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  rw [mixed22_coeff]
  decide
private def mixed23 : Rule := ⟨36, 80, 4096, 25224⟩
private def mixed23Exp : Fin 11 → Nat := ![3, 4, 4, 3, 3, 3, 4, 4, 5, 3, 4]
private theorem mixed23_coeff : verifyCoefficient residual7Graph (grid mixed23Exp) = (28 : F) := by decide +kernel
private theorem mixed23_valid : mixed23.Valid := by
  apply rule_valid mixed23 residual7 residual7Graph mixed23Exp residual7_injective (by decide)
    residual7_adj (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  rw [mixed23_coeff]
  decide
private def mixed24 : Rule := ⟨36, 72, 1, 14464⟩
private def mixed24Exp : Fin 11 → Nat := ![3, 3, 4, 3, 3, 4, 5, 3, 3, 4, 4]
private theorem mixed24_coeff : verifyCoefficient residual4Graph (grid mixed24Exp) = (1003 : F) := by decide +kernel
private theorem mixed24_valid : mixed24.Valid := by
  apply rule_valid mixed24 residual4 residual4Graph mixed24Exp residual4_injective (by decide)
    residual4_adj (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  rw [mixed24_coeff]
  decide
private def mixed25 : Rule := ⟨36, 72, 2049, 1040⟩
private def mixed25Exp : Fin 11 → Nat := ![3, 3, 3, 3, 3, 3, 5, 4, 4, 3, 5]
private theorem mixed25_coeff : verifyCoefficient residual4Graph (grid mixed25Exp) = (1006 : F) := by decide +kernel
private theorem mixed25_valid : mixed25.Valid := by
  apply rule_valid mixed25 residual4 residual4Graph mixed25Exp residual4_injective (by decide)
    residual4_adj (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  rw [mixed25_coeff]
  decide
private def mixed26 : Rule := ⟨36, 16385, 2048, 13448⟩
private def mixed26Exp : Fin 11 → Nat := ![3, 3, 4, 3, 3, 4, 4, 3, 4, 5, 4]
private theorem mixed26_coeff : verifyCoefficient residual3Graph (grid mixed26Exp) = (1008 : F) := by decide +kernel
private theorem mixed26_valid : mixed26.Valid := by
  apply rule_valid mixed26 residual3 residual3Graph mixed26Exp residual3_injective (by decide)
    residual3_adj (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  rw [mixed26_coeff]
  decide
private def mixed27 : Rule := ⟨36, 9, 0, 27842⟩
private def mixed27Exp : Fin 11 → Nat := ![3, 4, 3, 4, 4, 4, 4, 4, 2, 2, 4]
private theorem mixed27_coeff : verifyCoefficient residual8Graph (grid mixed27Exp) = (2 : F) := by decide +kernel
private theorem mixed27_valid : mixed27.Valid := by
  apply rule_valid mixed27 residual8 residual8Graph mixed27Exp residual8_injective (by decide)
    residual8_adj (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  rw [mixed27_coeff]
  decide
private def mixed28 : Rule := ⟨36, 9, 16450, 9344⟩
private def mixed28Exp : Fin 11 → Nat := ![3, 5, 3, 4, 5, 5, 4, 4, 2, 0, 3]
private theorem mixed28_coeff : verifyCoefficient residual8Graph (grid mixed28Exp) = (1006 : F) := by decide +kernel
private theorem mixed28_valid : mixed28.Valid := by
  apply rule_valid mixed28 residual8 residual8Graph mixed28Exp residual8_injective (by decide)
    residual8_adj (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  rw [mixed28_coeff]
  decide
private def mixed29 : Rule := ⟨36, 66, 513, 13584⟩
private def mixed29Exp : Fin 11 → Nat := ![4, 3, 3, 5, 5, 4, 4, 4, 4, 3, 3]
private theorem mixed29_coeff : verifyCoefficient residual6Graph (grid mixed29Exp) = (1006 : F) := by decide +kernel
private theorem mixed29_valid : mixed29.Valid := by
  apply rule_valid mixed29 residual6 residual6Graph mixed29Exp residual6_injective (by decide)
    residual6_adj (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  rw [mixed29_coeff]
  decide
private def mixed30 : Rule := ⟨36, 72, 0, 30081⟩
private def mixed30Exp : Fin 11 → Nat := ![4, 4, 4, 3, 3, 4, 4, 4, 2, 4, 3]
private theorem mixed30_coeff : verifyCoefficient residual4Graph (grid mixed30Exp) = (998 : F) := by decide +kernel
private theorem mixed30_valid : mixed30.Valid := by
  apply rule_valid mixed30 residual4 residual4Graph mixed30Exp residual4_injective (by decide)
    residual4_adj (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  rw [mixed30_coeff]
  decide
private def mixed31 : Rule := ⟨36, 1280, 0, 21185⟩
private def mixed31Exp : Fin 11 → Nat := ![4, 4, 4, 3, 4, 3, 4, 3, 4, 3, 3]
private theorem mixed31_coeff : verifyCoefficient residual2Graph (grid mixed31Exp) = (12 : F) := by decide +kernel
private theorem mixed31_valid : mixed31.Valid := by
  apply rule_valid mixed31 residual2 residual2Graph mixed31Exp residual2_injective (by decide)
    residual2_adj (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  rw [mixed31_coeff]
  decide
private def mixed32 : Rule := ⟨36, 257, 8, 30224⟩
private def mixed32Exp : Fin 11 → Nat := ![3, 4, 3, 3, 4, 4, 4, 4, 4, 3, 5]
private theorem mixed32_coeff : verifyCoefficient residual0Graph (grid mixed32Exp) = (3 : F) := by decide +kernel
private theorem mixed32_valid : mixed32.Valid := by
  apply rule_valid mixed32 residual0 residual0Graph mixed32Exp residual0_injective (by decide)
    residual0_adj (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  rw [mixed32_coeff]
  decide
private def mixed33 : Rule := ⟨36, 80, 0, 13962⟩
private def mixed33Exp : Fin 11 → Nat := ![3, 3, 4, 4, 3, 4, 4, 4, 4, 3, 4]
private theorem mixed33_coeff : verifyCoefficient residual7Graph (grid mixed33Exp) = (1003 : F) := by decide +kernel
private theorem mixed33_valid : mixed33.Valid := by
  apply rule_valid mixed33 residual7 residual7Graph mixed33Exp residual7_injective (by decide)
    residual7_adj (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  rw [mixed33_coeff]
  decide
private def mixed34 : Rule := ⟨36, 65, 16384, 5658⟩
private def mixed34Exp : Fin 11 → Nat := ![3, 5, 3, 4, 4, 3, 4, 4, 4, 3, 4]
private theorem mixed34_coeff : verifyCoefficient residual5Graph (grid mixed34Exp) = (12 : F) := by decide +kernel
private theorem mixed34_valid : mixed34.Valid := by
  apply rule_valid mixed34 residual5 residual5Graph mixed34Exp residual5_injective (by decide)
    residual5_adj (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  rw [mixed34_coeff]
  decide
private def mixed35 : Rule := ⟨36, 65, 512, 21530⟩
private def mixed35Exp : Fin 11 → Nat := ![3, 4, 3, 4, 5, 3, 4, 4, 4, 3, 4]
private theorem mixed35_coeff : verifyCoefficient residual5Graph (grid mixed35Exp) = (12 : F) := by decide +kernel
private theorem mixed35_valid : mixed35.Valid := by
  apply rule_valid mixed35 residual5 residual5Graph mixed35Exp residual5_injective (by decide)
    residual5_adj (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  rw [mixed35_coeff]
  decide
private def mixed36 : Rule := ⟨36, 65, 0, 24090⟩
private def mixed36Exp : Fin 11 → Nat := ![3, 4, 3, 4, 4, 3, 4, 4, 4, 4, 4]
private theorem mixed36_coeff : verifyCoefficient residual5Graph (grid mixed36Exp) = (15 : F) := by decide +kernel
private theorem mixed36_valid : mixed36.Valid := by
  apply rule_valid mixed36 residual5 residual5Graph mixed36Exp residual5_injective (by decide)
    residual5_adj (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  rw [mixed36_coeff]
  decide
private def mixed37 : Rule := ⟨36, 257, 2048, 5714⟩
private def mixed37Exp : Fin 11 → Nat := ![4, 3, 3, 4, 4, 3, 4, 4, 4, 5, 3]
private theorem mixed37_coeff : verifyCoefficient residual0Graph (grid mixed37Exp) = (4 : F) := by decide +kernel
private theorem mixed37_valid : mixed37.Valid := by
  apply rule_valid mixed37 residual0 residual0Graph mixed37Exp residual0_injective (by decide)
    residual0_adj (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  rw [mixed37_coeff]
  decide
private def mixed38 : Rule := ⟨36, 65, 8, 24978⟩
private def mixed38Exp : Fin 11 → Nat := ![4, 4, 4, 4, 3, 4, 3, 4, 3, 3, 5]
private theorem mixed38_coeff : verifyCoefficient residual5Graph (grid mixed38Exp) = (4 : F) := by decide +kernel
private theorem mixed38_valid : mixed38.Valid := by
  apply rule_valid mixed38 residual5 residual5Graph mixed38Exp residual5_injective (by decide)
    residual5_adj (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  rw [mixed38_coeff]
  decide
private def mixed39 : Rule := ⟨36, 65, 2048, 5658⟩
private def mixed39Exp : Fin 11 → Nat := ![3, 3, 3, 4, 4, 3, 4, 4, 4, 5, 4]
private theorem mixed39_coeff : verifyCoefficient residual5Graph (grid mixed39Exp) = (15 : F) := by decide +kernel
private theorem mixed39_valid : mixed39.Valid := by
  apply rule_valid mixed39 residual5 residual5Graph mixed39Exp residual5_injective (by decide)
    residual5_adj (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  rw [mixed39_coeff]
  decide
private def mixed40 : Rule := ⟨36, 65, 16640, 538⟩
private def mixed40Exp : Fin 11 → Nat := ![5, 5, 3, 4, 4, 3, 3, 4, 3, 3, 4]
private theorem mixed40_coeff : verifyCoefficient residual5Graph (grid mixed40Exp) = (1005 : F) := by decide +kernel
private theorem mixed40_valid : mixed40.Valid := by
  apply rule_valid mixed40 residual5 residual5Graph mixed40Exp residual5_injective (by decide)
    residual5_adj (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  rw [mixed40_coeff]
  decide
private def mixed41 : Rule := ⟨36, 65, 16386, 792⟩
private def mixed41Exp : Fin 11 → Nat := ![4, 5, 3, 5, 4, 3, 3, 4, 3, 3, 4]
private theorem mixed41_coeff : verifyCoefficient residual5Graph (grid mixed41Exp) = (997 : F) := by decide +kernel
private theorem mixed41_valid : mixed41.Valid := by
  apply rule_valid mixed41 residual5 residual5Graph mixed41Exp residual5_injective (by decide)
    residual5_adj (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  rw [mixed41_coeff]
  decide
private def mixed42 : Rule := ⟨36, 65, 512, 7194⟩
private def mixed42Exp : Fin 11 → Nat := ![3, 3, 3, 4, 5, 3, 4, 4, 4, 4, 4]
private theorem mixed42_coeff : verifyCoefficient residual5Graph (grid mixed42Exp) = (12 : F) := by decide +kernel
private theorem mixed42_valid : mixed42.Valid := by
  apply rule_valid mixed42 residual5 residual5Graph mixed42Exp residual5_injective (by decide)
    residual5_adj (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  rw [mixed42_coeff]
  decide
private def mixed43 : Rule := ⟨36, 9, 512, 3138⟩
private def mixed43Exp : Fin 11 → Nat := ![5, 4, 3, 3, 3, 4, 3, 4, 3, 2, 4]
private theorem mixed43_coeff : verifyCoefficient residual8Graph (grid mixed43Exp) = (1005 : F) := by decide +kernel
private theorem mixed43_valid : mixed43.Valid := by
  apply rule_valid mixed43 residual8 residual8Graph mixed43Exp residual8_injective (by decide)
    residual8_adj (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  rw [mixed43_coeff]
  decide
private def mixed44 : Rule := ⟨36, 65, 2, 28440⟩
private def mixed44Exp : Fin 11 → Nat := ![4, 4, 3, 5, 4, 4, 4, 4, 1, 4, 4]
private theorem mixed44_coeff : verifyCoefficient residual5Graph (grid mixed44Exp) = (1002 : F) := by decide +kernel
private theorem mixed44_valid : mixed44.Valid := by
  apply rule_valid mixed44 residual5 residual5Graph mixed44Exp residual5_injective (by decide)
    residual5_adj (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  rw [mixed44_coeff]
  decide
private def mixed45 : Rule := ⟨36, 65, 4096, 18586⟩
private def mixed45Exp : Fin 11 → Nat := ![3, 4, 4, 4, 3, 3, 3, 4, 5, 4, 4]
private theorem mixed45_coeff : verifyCoefficient residual5Graph (grid mixed45Exp) = (994 : F) := by decide +kernel
private theorem mixed45_valid : mixed45.Valid := by
  apply rule_valid mixed45 residual5 residual5Graph mixed45Exp residual5_injective (by decide)
    residual5_adj (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  rw [mixed45_coeff]
  decide
private def mixedRules : List Rule := [mixed0, mixed1, mixed2, mixed3, mixed4, mixed5, mixed6, mixed7, mixed8, mixed9, mixed10, mixed11, mixed12, mixed13, mixed14, mixed15, mixed16, mixed17, mixed18, mixed19, mixed20, mixed21, mixed22, mixed23, mixed24, mixed25, mixed26, mixed27, mixed28, mixed29, mixed30, mixed31, mixed32, mixed33, mixed34, mixed35, mixed36, mixed37, mixed38, mixed39, mixed40, mixed41, mixed42, mixed43, mixed44, mixed45]
private theorem mixedRules_valid : ∀ r ∈ mixedRules, Rule.Valid r := by
  intro r hr
  simp only [mixedRules, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mixed0_valid
  · exact mixed1_valid
  · exact mixed2_valid
  · exact mixed3_valid
  · exact mixed4_valid
  · exact mixed5_valid
  · exact mixed6_valid
  · exact mixed7_valid
  · exact mixed8_valid
  · exact mixed9_valid
  · exact mixed10_valid
  · exact mixed11_valid
  · exact mixed12_valid
  · exact mixed13_valid
  · exact mixed14_valid
  · exact mixed15_valid
  · exact mixed16_valid
  · exact mixed17_valid
  · exact mixed18_valid
  · exact mixed19_valid
  · exact mixed20_valid
  · exact mixed21_valid
  · exact mixed22_valid
  · exact mixed23_valid
  · exact mixed24_valid
  · exact mixed25_valid
  · exact mixed26_valid
  · exact mixed27_valid
  · exact mixed28_valid
  · exact mixed29_valid
  · exact mixed30_valid
  · exact mixed31_valid
  · exact mixed32_valid
  · exact mixed33_valid
  · exact mixed34_valid
  · exact mixed35_valid
  · exact mixed36_valid
  · exact mixed37_valid
  · exact mixed38_valid
  · exact mixed39_valid
  · exact mixed40_valid
  · exact mixed41_valid
  · exact mixed42_valid
  · exact mixed43_valid
  · exact mixed44_valid
  · exact mixed45_valid
end D5.S3.Combinatorics.Graph.Coloring.Knor.Support

namespace D5.S3.Combinatorics.Graph.Coloring.Knor.Support
open Finset

set_option maxHeartbeats 0
set_option maxRecDepth 32768

private theorem boundedMixed : ∀ r ∈ mixedRules, Rule.Bounded r := by
  intro r hr
  simp only [mixedRules, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals unfold Rule.Bounded; decide

private def mixedOrbit := orbit mixedRules

private theorem mixedCoverage :
    highMasks.all (fun s =>
      mixedInputTable &&& maskedNot (unionTables mixedOrbit (fun r => rightRuleTable r s)) == 0) =
    true := by decide +kernel

/-- When one support is large and the second has no exterior edge, either the
lists are colorable, or the second has size at most six with the exact permitted
shapes at size six. -/
theorem survivor_color_or_small_support_shape (L : V → Finset ℚ) (c d : ℚ)
    (hL : ∀ v, (L v).card = 6) (hcd : c ≠ d)
    (hc : High (encode (supportOfColor L c)))
    (hd : TriangleFree (encode (supportOfColor L d)))
    (he : ¬ HasExteriorEdge (encode (supportOfColor L d))) :
    Coloring L ∨ ((supportOfColor L d).card ≤ 6 ∧
      ((supportOfColor L d).card = 6 → AllowedShape (encode (supportOfColor L d)))) := by
  let s := encode (supportOfColor L c)
  let t := encode (supportOfColor L d)
  have hs : s < 32768 := encode_lt _
  have ht : t < 32768 := encode_lt _
  have hdec : decode t = supportOfColor L d := decode_encode _
  by_cases hbad : 6 < (decode t).card ∨ ((decode t).card = 6 ∧ ¬ AllowedShape t)
  · left
    have hsm := highMasks_cover hs hc
    have hcheck := List.all_eq_true.mp mixedCoverage s hsm
    obtain ⟨w, hw, hf⟩ := coverage_right mixedOrbit (orbit_bounded _) mixedInputTable s t hs ht
      (by simpa only [beq_iff_eq] using hcheck) ((mixedInputs_spec ht).mpr ⟨hd, he, hbad⟩)
    exact orbit_valid _ boundedMixed mixedRules_valid w hw L c d hL hcd hf
  · right
    push Not at hbad
    exact ⟨hdec ▸ hbad.1, fun heq => hbad.2 (hdec.symm ▸ heq)⟩


end D5.S3.Combinatorics.Graph.Coloring.Knor.Support
