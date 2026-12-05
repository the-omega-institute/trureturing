/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/Certificate15
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:helper-for-open-problem-resolution)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/OrderFour/Certificate.check15_orderFour; instance=D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/Certificate15.check15_4_largeSecond
   digest: Length-fifteen checker rejections for first groups with large second offsets. -/

import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.Shards

/-! Length-fifteen certificates for first groups with large second offsets. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem check15_4_largeSecond : ∀ size : Fin 4, ∀ second : Fin 4,
    hasWitness15InFirstGroup 4 (size.val + 3) (second.val + 12) = false := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem check15_6_largeSecond : ∀ size : Fin 4, ∀ second : Fin 5,
    hasWitness15InFirstGroup 6 (size.val + 3) (second.val + 11) = false := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem check15_8_largeSecond : ∀ size : Fin 4, ∀ second : Fin 7,
    hasWitness15InFirstGroup 8 (size.val + 3) (second.val + 9) = false := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem check15_4_size5_second11 : hasWitness15InFirstGroup 4 5 11 = false := by
  decide +kernel

theorem check15_8_size3_second7 : hasWitness15InFirstGroup 8 3 7 = false := by
  decide +kernel

theorem check15_8_size3_second8 : hasWitness15InFirstGroup 8 3 8 = false := by
  decide +kernel

end D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch
