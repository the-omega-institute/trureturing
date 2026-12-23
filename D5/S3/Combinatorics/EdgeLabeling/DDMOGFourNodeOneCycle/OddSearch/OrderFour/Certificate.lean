/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/OrderFour/Certificate
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:helper-for-open-problem-resolution)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/Minimum.oneCycle_fourNode_minimum; instance=D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/OrderFour/Certificate.check15_orderFour
   digest: Complete length-fifteen checker rejection at base order four. -/

import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.Certificate15
import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.Certificate15EmptyFirst
import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.Certificate15LateSix
import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderFour.Size3Second2
import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderFour.Size3Second3
import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderFour.Size3Second4
import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderFour.Size3Second5
import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderFour.Size3Second6
import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderFour.Size3Second7
import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderFour.Size3Second8
import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderFour.Size3Second9
import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderFour.Size3Second10
import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderFour.Size4Second2
import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderFour.Size4Second3
import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderFour.Size4Second4
import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderFour.Size4Second5
import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderFour.Size4Second6
import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderFour.Size4Second7
import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderFour.Size5Second2
import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderFour.Size5Second3
import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderFour.Size5Second4
import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderFour.Size5Second5
import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderFour.Size5Second6
import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderFour.Size5Second7
import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderFour.Size5Second8
import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderFour.Size5Second9
import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderFour.Size5Second10
import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderFour.Size6Second2
import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderFour.Size6Second3
import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderFour.Size6Second4
import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderFour.Size6Second5
import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderFour.Size6Second6
import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderFour.Size6Second7
import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderFour.Size6Second8

/-! The order-four certificate for length fifteen. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch

/-- The balanced-cover search at order four and length fifteen has no witness. -/
theorem check15_orderFour : hasWitness 4 15 = false := by
  apply hasWitness15_eq_false_of_firstGroups
  intro size hs b hb
  have hs' := List.mem_range'_1.mp hs
  have hb' := List.mem_range'_1.mp hb
  by_cases large : 12 ≤ b
  · let i : Fin 4 := ⟨size - 3, by omega⟩
    let j : Fin 4 := ⟨b - 12, by omega⟩
    have hi : i.val + 3 = size := by dsimp [i]; omega
    have hj : j.val + 12 = b := by dsimp [j]; omega
    simpa only [hi, hj] using check15_4_largeSecond i j
  have sizes : size = 3 ∨ size = 4 ∨ size = 5 ∨ size = 6 := by omega
  have seconds :
      b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9 ∨ b = 10 ∨ b = 11 := by omega
  rcases sizes with rfl | rfl | rfl | rfl
  · rcases seconds with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact check15_4_size3_second2
    · exact check15_4_size3_second3
    · exact check15_4_size3_second4
    · exact check15_4_size3_second5
    · exact check15_4_size3_second6
    · exact check15_4_size3_second7
    · exact check15_4_size3_second8
    · exact check15_4_size3_second9
    · exact check15_4_size3_second10
    · exact check15_4_size3_second11
  · rcases seconds with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact check15_4_size4_second2
    · exact check15_4_size4_second3
    · exact check15_4_size4_second4
    · exact check15_4_size4_second5
    · exact check15_4_size4_second6
    · exact check15_4_size4_second7
    · exact check15_4_size4_second8to11 0
    · exact check15_4_size4_second8to11 1
    · exact check15_4_size4_second8to11 2
    · exact check15_4_size4_second8to11 3
  · rcases seconds with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact check15_4_size5_second2
    · exact check15_4_size5_second3
    · exact check15_4_size5_second4
    · exact check15_4_size5_second5
    · exact check15_4_size5_second6
    · exact check15_4_size5_second7
    · exact check15_4_size5_second8
    · exact check15_4_size5_second9
    · exact check15_4_size5_second10
    · exact check15_4_size5_second11
  · rcases seconds with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact check15_4_size6_second2
    · exact check15_4_size6_second3
    · exact check15_4_size6_second4
    · exact check15_4_size6_second5
    · exact check15_4_size6_second6
    · exact check15_4_size6_second7
    · exact check15_4_size6_second8
    · exact check15_4_size6_second9
    · exact check15_4_size6_second10to11 0
    · exact check15_4_size6_second10to11 1

#print axioms check15_orderFour

end D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch
