/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/Certificate15Units6Size5Second9
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:helper-for-open-problem-resolution)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/OrderSix/Certificate.check15_orderSix; instance=D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/Certificate15Units6Size5Second9.check15_6_size5_second9
   digest: Length-fifteen checker rejection at order 6, first-group size 5 and second offset 9. -/

import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.FineShards

/-! Length-fifteen certificates split by balanced cover and first signed weight. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
set_option Elab.async false

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch

private def covers5_9 : List (List (List ℕ × List ℕ)) := [
  [([1, 9, 10], [12, 14]), ([2, 5], [13]), ([3, 6], [15]), ([4, 11], [7, 8])],
  [([1, 9, 11], [12, 15]), ([2, 6], [14]), ([3, 4], [13]), ([5, 10], [7, 8])],
  [([1, 9, 11], [13, 14]), ([2, 4], [12]), ([3, 6], [15]), ([5, 10], [7, 8])]]

/-- Reject the size-5 first group with second offset 9. -/
theorem check15_6_size5_second9 : hasWitness15InFirstGroup 6 5 9 = false := by
  apply reject15_of_unitCovers (by decide) (by decide) covers5_9
  · decide +kernel
  · intro groups hg k hk
    have bounds := List.mem_range'_1.mp (show k ∈ List.range' 1 _ from hk)
    have hkRange : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
    simp only [covers5_9, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl
    all_goals
      rcases hkRange with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals decide +kernel

#check check15_6_size5_second9
#print axioms check15_6_size5_second9


end D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch
