/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/OrderSix/Certificate
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:helper-for-open-problem-resolution)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/Minimum.oneCycle_fourNode_minimum; instance=D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/OrderSix/Certificate.check15_orderSix
   digest: Complete length-fifteen checker rejection at base order six. -/

import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.Certificate15
import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.Certificate15EmptyFirst
import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.Certificate15LateSix
import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.Certificate15Units6
import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.Certificate15Units6Size5Second8
import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.Certificate15Units6Size5Second9
import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.Certificate15Units6Size6
import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderSix.EmptySize4
import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderSix.EmptySize5
import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderSix.Size3Second2
import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderSix.Size3Second3
import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderSix.Size3Second4
import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderSix.Size3Second5
import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderSix.Size3Second6
import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderSix.Size3Second7
import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderSix.Size3Second8
import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderSix.Size5Second3
import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderSix.Size5Second4
import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderSix.Size5Second5
import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderSix.Size5Second6
import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderSix.Size5Second7
import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderSix.Size6Second2
import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderSix.Size6Second3

/-! The order-six certificate for length fifteen. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch

/-- The balanced-cover search at order six and length fifteen has no witness. -/
theorem check15_orderSix : hasWitness 6 15 = false := by
  apply hasWitness15_eq_false_of_firstGroups
  intro size hs b hb
  have hs' := List.mem_range'_1.mp hs
  have hb' := List.mem_range'_1.mp hb
  by_cases large : 11 ≤ b
  · let i : Fin 4 := ⟨size - 3, by omega⟩
    let j : Fin 5 := ⟨b - 11, by omega⟩
    have hi : i.val + 3 = size := by dsimp [i]; omega
    have hj : j.val + 11 = b := by dsimp [j]; omega
    simpa only [hi, hj] using check15_6_largeSecond i j
  have sizes : size = 3 ∨ size = 4 ∨ size = 5 ∨ size = 6 := by omega
  have seconds :
      b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9 ∨ b = 10 := by omega
  rcases sizes with rfl | rfl | rfl | rfl
  · rcases seconds with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact check15_6_size3_second2
    · exact check15_6_size3_second3
    · exact check15_6_size3_second4
    · exact check15_6_size3_second5
    · exact check15_6_size3_second6
    · exact check15_6_size3_second7
    · exact check15_6_size3_second8
    · exact check15_6_size3_second9to10 0
    · exact check15_6_size3_second9to10 1
  · rcases seconds with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact check15_6_size4_second2
    · exact check15_6_size4_second3
    · exact check15_6_size4_second4
    · exact check15_6_size4_second5
    · exact check15_6_size4_second6
    · exact check15_6_size4_second7
    · exact check15_6_size4_second8to10 0
    · exact check15_6_size4_second8to10 1
    · exact check15_6_size4_second8to10 2
  · rcases seconds with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact check15_6_size5_second2
    · exact check15_6_size5_second3
    · exact check15_6_size5_second4
    · exact check15_6_size5_second5
    · exact check15_6_size5_second6
    · exact check15_6_size5_second7
    · exact check15_6_size5_second8
    · exact check15_6_size5_second9
    · exact check15_6_size5_second10
  · rcases seconds with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact check15_6_size6_second2
    · exact check15_6_size6_second3
    · exact check15_6_size6_second4
    · exact check15_6_size6_second5
    · exact check15_6_size6_second6
    · exact check15_6_size6_second7
    · exact check15_6_size6_second8
    · exact check15_6_size6_second9
    · exact check15_6_size6_second10

#print axioms check15_orderSix

end D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch
