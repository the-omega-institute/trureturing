/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/OrderEight/Certificate
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:helper-for-open-problem-resolution)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/Minimum.oneCycle_fourNode_minimum; instance=D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/OrderEight/Certificate.check15_orderEight
   digest: Complete length-fifteen checker rejection at base order eight. -/

import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.Certificate15
import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.Certificate15EmptyFirst
import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.Certificate15Units8
import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.Certificate15Units8Size3Second2
import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.Certificate15Units8Size6Second2
import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderEight.Second3
import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderEight.Second4
import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderEight.Second5
import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderEight.Second6

/-! The order-eight certificate for length fifteen. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch

/-- The balanced-cover search at order eight and length fifteen has no witness. -/
theorem check15_orderEight : hasWitness 8 15 = false := by
  apply hasWitness15_eq_false_of_firstGroups
  intro size hs b hb
  have hs' := List.mem_range'_1.mp hs
  have hb' := List.mem_range'_1.mp hb
  by_cases large : 9 ≤ b
  · let i : Fin 4 := ⟨size - 3, by omega⟩
    let j : Fin 7 := ⟨b - 9, by omega⟩
    have hi : i.val + 3 = size := by dsimp [i]; omega
    have hj : j.val + 9 = b := by dsimp [j]; omega
    simpa only [hi, hj] using check15_8_largeSecond i j
  have sizes : size = 3 ∨ size = 4 ∨ size = 5 ∨ size = 6 := by omega
  have seconds : b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 := by omega
  rcases sizes with rfl | rfl | rfl | rfl
  · rcases seconds with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact check15_8_size3_second2
    · exact check15_8_size3_second3
    · exact check15_8_size3_second4
    · exact check15_8_size3_second5
    · exact check15_8_size3_second6
    · exact check15_8_size3_second7
    · exact check15_8_size3_second8
  · rcases seconds with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact check15_8_size4_second2
    · exact check15_8_size4_second3
    · exact check15_8_size4_second4
    · exact check15_8_size4_second5
    · exact check15_8_size4_second6
    · exact check15_8_size4_second7
    · exact check15_8_size4_second8
  · rcases seconds with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact check15_8_size5_second2
    · exact check15_8_size5_second3
    · exact check15_8_size5_second4
    · exact check15_8_size5_second5
    · exact check15_8_size5_second6
    · exact check15_8_size5_second7
    · exact check15_8_size5_second8
  · rcases seconds with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact check15_8_size6_second2
    · exact check15_8_size6_second3
    · exact check15_8_size6_second4
    · exact check15_8_size6_second5
    · exact check15_8_size6_second6
    · exact check15_8_size6_second7
    · exact check15_8_size6_second8

#print axioms check15_orderEight

end D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch
