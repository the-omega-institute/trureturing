/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/Certificate15Units8Size3Second2
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:helper-for-open-problem-resolution)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/OrderEight/Certificate.check15_orderEight; instance=D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/Certificate15Units8Size3Second2.check15_8_size3_second2
   digest: Length-fifteen checker rejection at order 8, first-group size 3 and second offset 2. -/

import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.FineShards

/-! Length-fifteen certificates split by balanced cover and first signed weight. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
set_option Elab.async false

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch

private def covers3_2 : List (List (List ℕ × List ℕ)) := [
  [([1, 2], [11]), ([3, 4], [15]), ([5, 6, 8], [13, 14]), ([7, 12], [9, 10])]]

/-- Reject the size-3 first group with second offset 2. -/
theorem check15_8_size3_second2 : hasWitness15InFirstGroup 8 3 2 = false := by
  apply reject15_of_unitCovers (by decide) (by decide) covers3_2
  · decide +kernel
  · intro groups hg k hk
    have bounds := List.mem_range'_1.mp (show k ∈ List.range' 1 _ from hk)
    have hkRange : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
    simp only [covers3_2, List.mem_cons, List.not_mem_nil, or_false] at hg
    subst groups
    all_goals
      rcases hkRange with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals decide +kernel

#check check15_8_size3_second2
#print axioms check15_8_size3_second2


end D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch
