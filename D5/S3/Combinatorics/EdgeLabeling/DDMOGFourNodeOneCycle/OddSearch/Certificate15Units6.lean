/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/Certificate15Units6
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:helper-for-open-problem-resolution)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/OrderSix/Certificate.check15_orderSix; instance=D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/Certificate15Units6.check15_6_size4_second4
   digest: Length-fifteen checker rejections for the designated first-group shards. -/

import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.FineShards

/-! Length-fifteen certificates for order 6 using the unit-imbalance budget. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
set_option Elab.async false

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch

/-- Reject the size-4 first group with second offset 4. -/
theorem check15_6_size4_second4 : hasWitness15InFirstGroup 6 4 4 = false :=
  reject15_of_unitGroup (by decide) (by decide) (by decide +kernel)

/-- Reject the size-4 first group with second offset 5. -/
theorem check15_6_size4_second5 : hasWitness15InFirstGroup 6 4 5 = false :=
  reject15_of_unitGroup (by decide) (by decide) (by decide +kernel)

/-- Reject the size-4 first group with second offset 6. -/
theorem check15_6_size4_second6 : hasWitness15InFirstGroup 6 4 6 = false :=
  reject15_of_unitGroup (by decide) (by decide) (by decide +kernel)

/-- Reject the size-4 first group with second offset 7. -/
theorem check15_6_size4_second7 : hasWitness15InFirstGroup 6 4 7 = false :=
  reject15_of_unitGroup (by decide) (by decide) (by decide +kernel)

/-- Reject the size-5 first group with second offset 10. -/
theorem check15_6_size5_second10 : hasWitness15InFirstGroup 6 5 10 = false :=
  reject15_of_unitGroup (by decide) (by decide) (by decide +kernel)

/-- Reject the size-6 first group with second offset 6. -/
theorem check15_6_size6_second6 : hasWitness15InFirstGroup 6 6 6 = false :=
  reject15_of_unitGroup (by decide) (by decide) (by decide +kernel)

/-- Reject the size-6 first group with second offset 7. -/
theorem check15_6_size6_second7 : hasWitness15InFirstGroup 6 6 7 = false :=
  reject15_of_unitGroup (by decide) (by decide) (by decide +kernel)

/-- Reject the size-6 first group with second offset 8. -/
theorem check15_6_size6_second8 : hasWitness15InFirstGroup 6 6 8 = false :=
  reject15_of_unitGroup (by decide) (by decide) (by decide +kernel)

#check check15_6_size4_second4
#print axioms check15_6_size4_second4
#check check15_6_size4_second5
#print axioms check15_6_size4_second5
#check check15_6_size4_second6
#print axioms check15_6_size4_second6
#check check15_6_size4_second7
#print axioms check15_6_size4_second7
#check check15_6_size5_second10
#print axioms check15_6_size5_second10
#check check15_6_size6_second6
#print axioms check15_6_size6_second6
#check check15_6_size6_second7
#print axioms check15_6_size6_second7
#check check15_6_size6_second8
#print axioms check15_6_size6_second8

end D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch
