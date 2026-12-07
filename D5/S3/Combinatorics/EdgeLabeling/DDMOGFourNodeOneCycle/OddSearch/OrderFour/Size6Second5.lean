/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/OrderFour/Size6Second5
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:helper-for-open-problem-resolution)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/OrderFour/Certificate.check15_orderFour; instance=D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/OrderFour/Size6Second5.check15_4_size6_second5
   digest: Length-fifteen checker rejection at order 4, first-group size 6 and second offset 5. -/

import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderFour.Covers

/-! The length-fifteen certificate for size 6 and second offset 5 at order four. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 20000000
set_option Elab.async false

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch

/-- Reject length fifteen with this size and second offset of the first group. -/
theorem check15_4_size6_second5 : hasWitness15InFirstGroup 4 6 5 = false :=
  OrderFour.reject (by decide) (by decide +kernel)

#print axioms check15_4_size6_second5

end D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch
