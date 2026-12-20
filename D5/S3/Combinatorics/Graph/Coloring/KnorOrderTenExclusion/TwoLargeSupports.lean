/- GID: D5/S3/Combinatorics/Graph/Coloring/KnorOrderTenExclusion/TwoLargeSupports
   generality: G
   mirror-B: none(waiver:covered-by-knor-order-ten-exclusion-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/KnorOrderTenExclusion.survivor_fin14_colorable; instance=D5/S3/Combinatorics/Graph/Coloring/KnorOrderTenExclusion/TwoLargeSupports.survivor_color_two_large_supports
   digest: Color six-lists with two large exterior supports. -/

import D5.S3.Combinatorics.Graph.Coloring.KnorOrderTenExclusion.Support
import D5.S3.Combinatorics.Graph.Coloring.KnorOrderTenExclusion.SupportTables

/-! Color six-lists with two large exterior supports. -/

namespace D5.S3.Combinatorics.Graph.Coloring.Knor.Support
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 32768
private def highResidual0 : Fin 11 → V := ![6, 14, 8, 1, 9, 0, 13, 4, 12, 11, 3]
private def highResidual0Bits : Fin 11 → Nat := ![838, 1477, 1731, 1712, 1512, 984, 1847, 1854, 1779, 1517, 990]
private def highResidual0Graph := matrixGraph highResidual0Bits (by decide) (by decide)
instance : DecidableRel highResidual0Graph.Adj := inferInstanceAs (DecidableRel (matrixGraph ..).Adj)
private theorem highResidual0_injective : Function.Injective highResidual0 := by decide +kernel
private theorem highResidual0_adj : ∀ i j, highResidual0Graph.Adj i j ↔ G.Adj (highResidual0 i) (highResidual0 j) := by decide +kernel
private def highResidual1 : Fin 11 → V := ![8, 14, 6, 1, 9, 0, 13, 10, 12, 11, 3]
private def highResidual1Bits : Fin 11 → Nat := ![1606, 1477, 963, 1712, 1512, 984, 1975, 1918, 1782, 1517, 987]
private def highResidual1Graph := matrixGraph highResidual1Bits (by decide) (by decide)
instance : DecidableRel highResidual1Graph.Adj := inferInstanceAs (DecidableRel (matrixGraph ..).Adj)
private theorem highResidual1_injective : Function.Injective highResidual1 := by decide +kernel
private theorem highResidual1_adj : ∀ i j, highResidual1Graph.Adj i j ↔ G.Adj (highResidual1 i) (highResidual1 j) := by decide +kernel
private def high0 : Rule := ⟨36, 1152, 8, 6144⟩
private def high0Exp : Fin 11 → Nat := ![3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 5]
private theorem high0_coeff : verifyCoefficient highResidual0Graph (grid high0Exp) = (41 : F) := by decide +kernel
private theorem high0_valid : high0.Valid := by
  apply rule_valid high0 highResidual0 highResidual0Graph high0Exp highResidual0_injective (by decide)
    highResidual0_adj (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  rw [high0_coeff]
  decide
private def high1 : Rule := ⟨36, 1152, 0, 17219⟩
private def high1Exp : Fin 11 → Nat := ![4, 4, 4, 4, 4, 4, 3, 2, 2, 3, 3]
private theorem high1_coeff : verifyCoefficient highResidual0Graph (grid high1Exp) = (1001 : F) := by decide +kernel
private theorem high1_valid : high1.Valid := by
  apply rule_valid high1 highResidual0 highResidual0Graph high1Exp highResidual0_injective (by decide)
    highResidual0_adj (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  rw [high1_coeff]
  decide
private def high2 : Rule := ⟨36, 1152, 0, 2817⟩
private def high2Exp : Fin 11 → Nat := ![3, 3, 4, 3, 4, 4, 3, 3, 3, 4, 3]
private theorem high2_coeff : verifyCoefficient highResidual0Graph (grid high2Exp) = (1008 : F) := by decide +kernel
private theorem high2_valid : high2.Valid := by
  apply rule_valid high2 highResidual0 highResidual0Graph high2Exp highResidual0_injective (by decide)
    highResidual0_adj (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  rw [high2_coeff]
  decide
private def high3 : Rule := ⟨36, 1152, 257, 16896⟩
private def high3Exp : Fin 11 → Nat := ![3, 4, 5, 3, 4, 5, 3, 3, 1, 3, 3]
private theorem high3_coeff : verifyCoefficient highResidual0Graph (grid high3Exp) = (1000 : F) := by decide +kernel
private theorem high3_valid : high3.Valid := by
  apply rule_valid high3 highResidual0 highResidual0Graph high3Exp highResidual0_injective (by decide)
    highResidual0_adj (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  rw [high3_coeff]
  decide
private def high4 : Rule := ⟨36, 1152, 1, 17154⟩
private def high4Exp : Fin 11 → Nat := ![3, 4, 4, 4, 4, 5, 3, 3, 2, 3, 2]
private theorem high4_coeff : verifyCoefficient highResidual0Graph (grid high4Exp) = (1007 : F) := by decide +kernel
private theorem high4_valid : high4.Valid := by
  apply rule_valid high4 highResidual0 highResidual0Graph high4Exp highResidual0_injective (by decide)
    highResidual0_adj (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  rw [high4_coeff]
  decide
private def high5 : Rule := ⟨36, 1152, 769, 0⟩
private def high5Exp : Fin 11 → Nat := ![3, 3, 5, 3, 5, 5, 3, 3, 2, 3, 2]
private theorem high5_coeff : verifyCoefficient highResidual0Graph (grid high5Exp) = (2 : F) := by decide +kernel
private theorem high5_valid : high5.Valid := by
  apply rule_valid high5 highResidual0 highResidual0Graph high5Exp highResidual0_injective (by decide)
    highResidual0_adj (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  rw [high5_coeff]
  decide
private def high6 : Rule := ⟨36, 1152, 0, 2563⟩
private def high6Exp : Fin 11 → Nat := ![3, 3, 3, 4, 4, 4, 3, 3, 3, 4, 3]
private theorem high6_coeff : verifyCoefficient highResidual0Graph (grid high6Exp) = (994 : F) := by decide +kernel
private theorem high6_valid : high6.Valid := by
  apply rule_valid high6 highResidual0 highResidual0Graph high6Exp highResidual0_injective (by decide)
    highResidual0_adj (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  rw [high6_coeff]
  decide
private def high7 : Rule := ⟨36, 1152, 512, 259⟩
private def high7Exp : Fin 11 → Nat := ![3, 3, 4, 4, 5, 4, 3, 2, 3, 3, 3]
private theorem high7_coeff : verifyCoefficient highResidual0Graph (grid high7Exp) = (1003 : F) := by decide +kernel
private theorem high7_valid : high7.Valid := by
  apply rule_valid high7 highResidual0 highResidual0Graph high7Exp highResidual0_injective (by decide)
    highResidual0_adj (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  rw [high7_coeff]
  decide
private def high8 : Rule := ⟨36, 1152, 514, 0⟩
private def high8Exp : Fin 11 → Nat := ![3, 3, 3, 5, 5, 3, 3, 3, 3, 3, 3]
private theorem high8_coeff : verifyCoefficient highResidual0Graph (grid high8Exp) = (24 : F) := by decide +kernel
private theorem high8_valid : high8.Valid := by
  apply rule_valid high8 highResidual0 highResidual0Graph high8Exp highResidual0_injective (by decide)
    highResidual0_adj (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  rw [high8_coeff]
  decide
private def high9 : Rule := ⟨36, 1152, 0, 17162⟩
private def high9Exp : Fin 11 → Nat := ![3, 4, 4, 4, 4, 3, 3, 3, 2, 3, 4]
private theorem high9_coeff : verifyCoefficient highResidual0Graph (grid high9Exp) = (1005 : F) := by decide +kernel
private theorem high9_valid : high9.Valid := by
  apply rule_valid high9 highResidual0 highResidual0Graph high9Exp highResidual0_injective (by decide)
    highResidual0_adj (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  rw [high9_coeff]
  decide
private def high10 : Rule := ⟨36, 144, 4672, 0⟩
private def high10Exp : Fin 11 → Nat := ![3, 3, 5, 3, 5, 3, 2, 3, 5, 3, 3]
private theorem high10_coeff : verifyCoefficient highResidual1Graph (grid high10Exp) = (1007 : F) := by decide +kernel
private theorem high10_valid : high10.Valid := by
  apply rule_valid high10 highResidual1 highResidual1Graph high10Exp highResidual1_injective (by decide)
    highResidual1_adj (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  rw [high10_coeff]
  decide
private def high11 : Rule := ⟨36, 1152, 8, 258⟩
private def high11Exp : Fin 11 → Nat := ![3, 3, 4, 4, 3, 3, 3, 3, 3, 3, 5]
private theorem high11_coeff : verifyCoefficient highResidual0Graph (grid high11Exp) = (1000 : F) := by decide +kernel
private theorem high11_valid : high11.Valid := by
  apply rule_valid high11 highResidual0 highResidual0Graph high11Exp highResidual0_injective (by decide)
    highResidual0_adj (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  rw [high11_coeff]
  decide
private def high12 : Rule := ⟨36, 144, 20480, 9⟩
private def high12Exp : Fin 11 → Nat := ![2, 5, 3, 3, 3, 4, 3, 3, 5, 3, 4]
private theorem high12_coeff : verifyCoefficient highResidual1Graph (grid high12Exp) = (3 : F) := by decide +kernel
private theorem high12_valid : high12.Valid := by
  apply rule_valid high12 highResidual1 highResidual1Graph high12Exp highResidual1_injective (by decide)
    highResidual1_adj (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  rw [high12_coeff]
  decide
private def high13 : Rule := ⟨36, 1152, 2049, 4096⟩
private def high13Exp : Fin 11 → Nat := ![3, 3, 3, 3, 3, 5, 3, 3, 4, 5, 2]
private theorem high13_coeff : verifyCoefficient highResidual0Graph (grid high13Exp) = (1008 : F) := by decide +kernel
private theorem high13_valid : high13.Valid := by
  apply rule_valid high13 highResidual0 highResidual0Graph high13Exp highResidual0_injective (by decide)
    highResidual0_adj (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  rw [high13_coeff]
  decide
private def highRules : List Rule := [high0, high1, high2, high3, high4, high5, high6, high7, high8, high9, high10, high11, high12, high13]
private theorem highRules_valid : ∀ r ∈ highRules, Rule.Valid r := by
  intro r hr
  simp only [highRules, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact high0_valid
  · exact high1_valid
  · exact high2_valid
  · exact high3_valid
  · exact high4_valid
  · exact high5_valid
  · exact high6_valid
  · exact high7_valid
  · exact high8_valid
  · exact high9_valid
  · exact high10_valid
  · exact high11_valid
  · exact high12_valid
  · exact high13_valid
end D5.S3.Combinatorics.Graph.Coloring.Knor.Support

namespace D5.S3.Combinatorics.Graph.Coloring.Knor.Support

set_option maxHeartbeats 0
set_option maxRecDepth 32768

private theorem boundedHigh : ∀ r ∈ highRules, Rule.Bounded r := by
  intro r hr
  simp only [highRules, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (unfold Rule.Bounded; decide)

private def highOrbit := orbit highRules ++ (orbit highRules).map Rule.swap

private theorem highOrbit_bounded : ∀ r ∈ highOrbit, r.Bounded := by
  intro r hr
  rcases List.mem_append.mp hr with h | h
  · exact orbit_bounded _ r h
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h
    exact Rule.swap_bounded (orbit_bounded _ w hw)

private theorem highOrbit_valid : ∀ r ∈ highOrbit, r.Valid := by
  intro r hr
  rcases List.mem_append.mp hr with h | h
  · exact orbit_valid _ boundedHigh highRules_valid r h
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h
    exact Rule.swap_valid (orbit_valid _ boundedHigh highRules_valid w hw)

private theorem highCoverage :
    highMasks.all (fun s =>
      highTable &&& maskedNot (unionTables highOrbit (fun r => rightRuleTable r s)) == 0) =
    true := by decide +kernel

/-- Two distinct colors of triangle-free support size twelve imply a list coloring
of the survivor. The two supports may coincide. -/
theorem survivor_color_two_large_supports (L : V → Finset ℚ) (c d : ℚ)
    (hL : ∀ v, (L v).card = 6) (hcd : c ≠ d)
    (hc : High (encode (supportOfColor L c))) (hd : High (encode (supportOfColor L d))) :
    Coloring L := by
  let s := encode (supportOfColor L c)
  let t := encode (supportOfColor L d)
  have hs : s < 32768 := encode_lt _
  have ht : t < 32768 := encode_lt _
  have hsm := highMasks_cover hs hc
  have hcheck := List.all_eq_true.mp highCoverage s hsm
  obtain ⟨w, hw, hf⟩ := coverage_right highOrbit highOrbit_bounded highTable s t hs ht
    (by simpa only [beq_iff_eq] using hcheck) ((test_high ht).mpr hd)
  exact highOrbit_valid w hw L c d hL hcd hf


end D5.S3.Combinatorics.Graph.Coloring.Knor.Support
