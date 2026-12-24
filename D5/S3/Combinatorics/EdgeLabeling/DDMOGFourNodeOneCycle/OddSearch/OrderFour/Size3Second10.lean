/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/OrderFour/Size3Second10
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:helper-for-open-problem-resolution)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/OrderFour/Certificate.check15_orderFour; instance=D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/OrderFour/Size3Second10.check15_4_size3_second10
   digest: Length-fifteen checker rejection at order 4, first-group size 3 and second offset 10. -/

import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.MaskedTrace

/-! The length-fifteen certificate for size 3 and second offset 10 at order four. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 20000000
set_option Elab.async false

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch
open OrderFour

private def first : Split := ⟨[1, 10], [15]⟩
private def groups : List Split := known_second_groups first
private def check : Split → Bool := checkSecondBits first

private theorem slice1 : checkSlice groups check 14 0 = false := by
  check_order_four_slice first

private theorem slice2 : checkSlice groups check 14 1 = false := by
  check_order_four_slice first

private theorem slice3 : checkSlice groups check 14 2 = false := by
  check_order_four_slice first

private theorem slice4 : checkSlice groups check 14 3 = false := by
  check_order_four_slice first

private theorem slice5 : checkSlice groups check 14 4 = false := by
  check_order_four_slice first

private theorem slice6 : checkSlice groups check 14 5 = false := by
  check_order_four_slice first

private theorem slice7 : checkSlice groups check 14 6 = false := by
  check_order_four_slice first

private theorem slice8 : checkSlice groups check 14 7 = false := by
  check_order_four_slice first

private theorem slice9 : checkSlice groups check 14 8 = false := by
  check_order_four_slice first

private theorem slice10 : checkSlice groups check 14 9 = false := by
  check_order_four_slice first

private theorem slice11 : checkSlice groups check 14 10 = false := by
  check_order_four_slice first

private theorem slice12 : checkSlice groups check 14 11 = false := by
  check_order_four_slice first

private theorem slice13 : checkSlice groups check 14 12 = false := by
  check_order_four_slice first

private theorem slice14 : checkSlice groups check 14 13 = false := by
  check_order_four_slice first

private theorem slice15 : checkSlice groups check 14 14 = false := by
  check_order_four_slice first

private theorem slice16 : checkSlice groups check 14 15 = false := by
  check_order_four_slice first

private theorem slice17 : checkSlice groups check 14 16 = false := by
  check_order_four_slice first

private theorem slice18 : checkSlice groups check 14 17 = false := by
  check_order_four_slice first

private theorem slice19 : checkSlice groups check 14 18 = false := by
  check_order_four_slice first

private theorem allGroups : groups.any check = false := by
  apply reject_slices groups check (width := 14) (count := 19) (by decide) (by decide +kernel)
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
  · exact slice17
  · exact slice18
  · exact slice19

/-- Reject length fifteen with this size and second offset of the first group. -/
theorem check15_4_size3_second10 : hasWitness15InFirstGroup 4 3 10 = false := by
  apply reject_of_first (by decide)
  intro s hs
  have eq : firstGroups 3 10 = [first] := by rfl
  rw [eq, List.mem_singleton] at hs
  subst s
  rw [checkGroup_eq_any_second]
  have eq : (secondGroups first).any (checkSecondBits first) =
      (secondGroups first).any (checkSecond first) :=
    List.any_congr rfl (checkSecondBits_eq first)
  rw [← eq, show secondGroups first = groups by rfl]
  exact allGroups

#print axioms check15_4_size3_second10

end D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch
