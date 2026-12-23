/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/OrderFour/Size4Second3
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:helper-for-open-problem-resolution)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/OrderFour/Certificate.check15_orderFour; instance=D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/OrderFour/Size4Second3.check15_4_size4_second3
   digest: Length-fifteen checker rejection at order 4, first-group size 4 and second offset 3. -/

import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.MaskedTrace

/-! The length-fifteen certificate for size 4 and second offset 3 at order four. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 20000000
set_option Elab.async false

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch
open OrderFour

private def groups : List Split := known_first_groups 4, 3
private def check : Split → Bool := checkGroup

private theorem slice1 : checkSlice groups check 1 0 = false := by
  check_order_four_slice

private theorem slice2 : checkSlice groups check 1 1 = false := by
  check_order_four_slice

private theorem slice3 : checkSlice groups check 1 2 = false := by
  check_order_four_slice

private theorem slice4 : checkSlice groups check 1 3 = false := by
  check_order_four_slice

private theorem slice5 : checkSlice groups check 1 4 = false := by
  check_order_four_slice

private theorem slice6 : checkSlice groups check 1 5 = false := by
  check_order_four_slice

private theorem slice7 : checkSlice groups check 1 6 = false := by
  check_order_four_slice

private theorem slice8 : checkSlice groups check 1 7 = false := by
  check_order_four_slice

private theorem slice9 : checkSlice groups check 1 8 = false := by
  check_order_four_slice

private theorem slice10 : checkSlice groups check 1 9 = false := by
  check_order_four_slice

private theorem allGroups : groups.any check = false := by
  apply reject_slices groups check (width := 1) (count := 10) (by decide) (by decide +kernel)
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

/-- Reject length fifteen with this size and second offset of the first group. -/
theorem check15_4_size4_second3 : hasWitness15InFirstGroup 4 4 3 = false := by
  exact reject (by decide) allGroups

#print axioms check15_4_size4_second3

end D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch
