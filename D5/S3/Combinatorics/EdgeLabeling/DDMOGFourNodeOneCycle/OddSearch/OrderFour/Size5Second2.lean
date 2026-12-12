/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/OrderFour/Size5Second2
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:helper-for-open-problem-resolution)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/OrderFour/Certificate.check15_orderFour; instance=D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/OrderFour/Size5Second2.check15_4_size5_second2
   digest: Length-fifteen checker rejection at order 4, first-group size 5 and second offset 2. -/

import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.MaskedTrace

/-! The length-fifteen certificate for size 5 and second offset 2 at order four. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 20000000
set_option Elab.async false

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch
open OrderFour

private def groups : List Split := known_first_groups 5, 2
private def check : Split → Bool := checkGroup

private theorem slice1 : checkSlice groups check 4 0 = false := by
  check_order_four_slice

private theorem slice2 : checkSlice groups check 4 1 = false := by
  check_order_four_slice

private theorem slice3 : checkSlice groups check 4 2 = false := by
  check_order_four_slice

private theorem slice4 : checkSlice groups check 4 3 = false := by
  check_order_four_slice

private theorem slice5 : checkSlice groups check 4 4 = false := by
  check_order_four_slice

private theorem slice6 : checkSlice groups check 4 5 = false := by
  check_order_four_slice

private theorem slice7 : checkSlice groups check 4 6 = false := by
  check_order_four_slice

private theorem slice8 : checkSlice groups check 4 7 = false := by
  check_order_four_slice

private theorem slice9 : checkSlice groups check 4 8 = false := by
  check_order_four_slice

private theorem slice10 : checkSlice groups check 4 9 = false := by
  check_order_four_slice

private theorem slice11 : checkSlice groups check 4 10 = false := by
  check_order_four_slice

private theorem slice12 : checkSlice groups check 4 11 = false := by
  check_order_four_slice

private theorem slice13 : checkSlice groups check 4 12 = false := by
  check_order_four_slice

private theorem slice14 : checkSlice groups check 4 13 = false := by
  check_order_four_slice

private theorem slice15 : checkSlice groups check 4 14 = false := by
  check_order_four_slice

private theorem slice16 : checkSlice groups check 4 15 = false := by
  check_order_four_slice

private theorem allGroups : groups.any check = false := by
  apply reject_slices groups check (width := 4) (count := 16) (by decide) (by decide +kernel)
  intro i
  fin_cases i
  · exact slice1
  · exact slice2
  · exact slice3
  · exact slice4
  · exact slice5
  · exact slice6
  · exact slice7
  · exact slice8
  · exact slice9
  · exact slice10
  · exact slice11
  · exact slice12
  · exact slice13
  · exact slice14
  · exact slice15
  · exact slice16

/-- Reject length fifteen with this size and second offset of the first group. -/
theorem check15_4_size5_second2 : hasWitness15InFirstGroup 4 5 2 = false := by
  exact reject (by decide) allGroups

#print axioms check15_4_size5_second2

end D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch
