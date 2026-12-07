/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/OrderSix/EmptySize4
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:helper-for-open-problem-resolution)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/OrderSix/Certificate.check15_orderSix; instance=D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/OrderSix/EmptySize4.check15_6_size4_second2
   digest: Length-fifteen checker rejections for the designated first-group shards. -/

import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.FineShards

/-! Empty balanced-cover shards at order six and length fifteen. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option Elab.async false

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch

set_option maxHeartbeats 10000000 in
/-- Reject the size-4 first group with second offset 2. -/
theorem check15_6_size4_second2 : hasWitness15InFirstGroup 6 4 2 = false :=
  reject15_of_unitCovers (by decide) (by decide) [] (by decide +kernel)
    (by simp)

#print axioms check15_6_size4_second2

set_option maxHeartbeats 10000000 in
/-- Reject the size-4 first group with second offset 3. -/
theorem check15_6_size4_second3 : hasWitness15InFirstGroup 6 4 3 = false :=
  reject15_of_unitCovers (by decide) (by decide) [] (by decide +kernel)
    (by simp)

#print axioms check15_6_size4_second3

end D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch
