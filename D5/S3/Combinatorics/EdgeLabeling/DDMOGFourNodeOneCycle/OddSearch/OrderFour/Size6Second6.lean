import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderFour.Covers

/-! The length-fifteen certificate for size 6 and second offset 6 at order four. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 20000000
set_option Elab.async false

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch

/-- Reject length fifteen with this size and second offset of the first group. -/
theorem check15_4_size6_second6 : hasWitness15InFirstGroup 4 6 6 = false :=
  OrderFour.reject (by decide) (by decide +kernel)

#print axioms check15_4_size6_second6

end D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch
