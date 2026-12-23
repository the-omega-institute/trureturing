/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/OrderFour/Size5Second10
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:helper-for-open-problem-resolution)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/OrderFour/Certificate.check15_orderFour; instance=D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/OrderFour/Size5Second10.check15_4_size5_second10
   digest: Length-fifteen checker rejection at order 4, first-group size 5 and second offset 10. -/

import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.MaskedTrace

/-! The length-fifteen certificate for size 5 and second offset 10 at order four. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 20000000
set_option Elab.async false

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch

open OrderFour

/-- Reject length fifteen with this size and second offset of the first group. -/
theorem check15_4_size5_second10 : hasWitness15InFirstGroup 4 5 10 = false :=
  OrderFour.reject (by decide) (by check_order_four_slice)

#print axioms check15_4_size5_second10

end D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch
