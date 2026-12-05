/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/OrderSix/Size6Second2
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:helper-for-open-problem-resolution)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/OrderSix/Certificate.check15_orderSix; instance=D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/OrderSix/Size6Second2.check15_6_size6_second2
   digest: Length-fifteen checker rejection at order 6, first-group size 6 and second offset 2. -/

import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.FineShards

/-! Length-fifteen exact covers and trace rejections for size 6, second offset 2. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option Elab.async false

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch

set_option maxHeartbeats 20000000 in
/-- Reject the size-6 first group with second offset 2. -/
theorem check15_6_size6_second2 : hasWitness15InFirstGroup 6 6 2 = false :=
  reject15_of_unitCovers (by decide) (by decide) [] (by decide +kernel)
    (by simp)

#print axioms check15_6_size6_second2

end D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch
