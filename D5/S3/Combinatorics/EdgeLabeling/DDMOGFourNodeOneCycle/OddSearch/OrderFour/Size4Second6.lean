/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/OrderFour/Size4Second6
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:helper-for-open-problem-resolution)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/OrderFour/Certificate.check15_orderFour; instance=D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/OrderFour/Size4Second6.check15_4_size4_second6
   digest: Length-fifteen checker rejection at order 4, first-group size 4 and second offset 6. -/

import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.MaskedTrace

/-! The length-fifteen certificate for size 4 and second offset 6 at order four. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 20000000
set_option Elab.async false

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch
open OrderFour

private def groups : List Split := known_first_groups 4, 6
private def check : Split → Bool := checkGroupBits

private theorem slice1 : checkSlice groups check 1 0 = false := by
  check_order_four_slice

private theorem slice2 : checkSlice groups check 1 1 = false := by
  check_order_four_slice

private theorem slice3 : checkSlice groups check 1 2 = false := by
  check_order_four_slice

private theorem slice4 : checkSlice groups check 1 3 = false := by
  check_order_four_slice

private theorem allGroups : groups.any check = false := by
  apply reject_slices groups check (width := 1) (count := 4) (by decide) (by decide +kernel)
  intro i
  fin_cases i
  · exact slice1
  · exact slice2
  · exact slice3
  · exact slice4

/-- Reject length fifteen with this size and second offset of the first group. -/
theorem check15_4_size4_second6 : hasWitness15InFirstGroup 4 4 6 = false := by
  have eq : groups.any checkGroupBits = groups.any checkGroup :=
    List.any_congr rfl checkGroupBits_eq
  exact reject (by decide) (eq.symm.trans allGroups)

#print axioms check15_4_size4_second6

end D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch
