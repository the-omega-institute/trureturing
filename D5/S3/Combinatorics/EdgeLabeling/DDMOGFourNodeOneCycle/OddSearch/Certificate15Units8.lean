/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/Certificate15Units8
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:helper-for-open-problem-resolution)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/OrderEight/Certificate.check15_orderEight; instance=D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/Certificate15Units8.check15_8_size4_second2
   digest: Length-fifteen checker rejections for the designated first-group shards. -/

import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.FineShards

/-! Length-fifteen certificates for order 8 using the unit-imbalance budget. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
set_option Elab.async false

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch

/-- Reject the size-4 first group with second offset 2. -/
theorem check15_8_size4_second2 : hasWitness15InFirstGroup 8 4 2 = false :=
  reject15_of_unitGroup (by decide) (by decide) (by decide +kernel)

/-- Reject the size-4 first group with second offset 3. -/
theorem check15_8_size4_second3 : hasWitness15InFirstGroup 8 4 3 = false :=
  reject15_of_unitGroup (by decide) (by decide) (by decide +kernel)

/-- Reject the size-4 first group with second offset 4. -/
theorem check15_8_size4_second4 : hasWitness15InFirstGroup 8 4 4 = false :=
  reject15_of_unitGroup (by decide) (by decide) (by decide +kernel)

/-- Reject the size-4 first group with second offset 5. -/
theorem check15_8_size4_second5 : hasWitness15InFirstGroup 8 4 5 = false :=
  reject15_of_unitGroup (by decide) (by decide) (by decide +kernel)

/-- Reject the size-4 first group with second offset 6. -/
theorem check15_8_size4_second6 : hasWitness15InFirstGroup 8 4 6 = false :=
  reject15_of_unitGroup (by decide) (by decide) (by decide +kernel)

/-- Reject the size-4 first group with second offset 7. -/
theorem check15_8_size4_second7 : hasWitness15InFirstGroup 8 4 7 = false :=
  reject15_of_unitGroup (by decide) (by decide) (by decide +kernel)

/-- Reject the size-5 first group with second offset 2. -/
theorem check15_8_size5_second2 : hasWitness15InFirstGroup 8 5 2 = false :=
  reject15_of_unitGroup (by decide) (by decide) (by decide +kernel)

/-- Reject the size-5 first group with second offset 3. -/
theorem check15_8_size5_second3 : hasWitness15InFirstGroup 8 5 3 = false :=
  reject15_of_unitGroup (by decide) (by decide) (by decide +kernel)

/-- Reject the size-5 first group with second offset 4. -/
theorem check15_8_size5_second4 : hasWitness15InFirstGroup 8 5 4 = false :=
  reject15_of_unitGroup (by decide) (by decide) (by decide +kernel)

/-- Reject the size-5 first group with second offset 5. -/
theorem check15_8_size5_second5 : hasWitness15InFirstGroup 8 5 5 = false :=
  reject15_of_unitGroup (by decide) (by decide) (by decide +kernel)

/-- Reject the size-5 first group with second offset 6. -/
theorem check15_8_size5_second6 : hasWitness15InFirstGroup 8 5 6 = false :=
  reject15_of_unitGroup (by decide) (by decide) (by decide +kernel)

/-- Reject the size-5 first group with second offset 7. -/
theorem check15_8_size5_second7 : hasWitness15InFirstGroup 8 5 7 = false :=
  reject15_of_unitGroup (by decide) (by decide) (by decide +kernel)

/-- Reject the size-5 first group with second offset 8. -/
theorem check15_8_size5_second8 : hasWitness15InFirstGroup 8 5 8 = false :=
  reject15_of_unitGroup (by decide) (by decide) (by decide +kernel)

/-- Reject the size-6 first group with second offset 3. -/
theorem check15_8_size6_second3 : hasWitness15InFirstGroup 8 6 3 = false :=
  reject15_of_unitGroup (by decide) (by decide) (by decide +kernel)

/-- Reject the size-6 first group with second offset 4. -/
theorem check15_8_size6_second4 : hasWitness15InFirstGroup 8 6 4 = false :=
  reject15_of_unitGroup (by decide) (by decide) (by decide +kernel)

/-- Reject the size-6 first group with second offset 5. -/
theorem check15_8_size6_second5 : hasWitness15InFirstGroup 8 6 5 = false :=
  reject15_of_unitGroup (by decide) (by decide) (by decide +kernel)

/-- Reject the size-6 first group with second offset 6. -/
theorem check15_8_size6_second6 : hasWitness15InFirstGroup 8 6 6 = false :=
  reject15_of_unitGroup (by decide) (by decide) (by decide +kernel)

/-- Reject the size-6 first group with second offset 7. -/
theorem check15_8_size6_second7 : hasWitness15InFirstGroup 8 6 7 = false :=
  reject15_of_unitGroup (by decide) (by decide) (by decide +kernel)

/-- Reject the size-6 first group with second offset 8. -/
theorem check15_8_size6_second8 : hasWitness15InFirstGroup 8 6 8 = false :=
  reject15_of_unitGroup (by decide) (by decide) (by decide +kernel)

#check check15_8_size4_second2
#print axioms check15_8_size4_second2
#check check15_8_size4_second3
#print axioms check15_8_size4_second3
#check check15_8_size4_second4
#print axioms check15_8_size4_second4
#check check15_8_size4_second5
#print axioms check15_8_size4_second5
#check check15_8_size4_second6
#print axioms check15_8_size4_second6
#check check15_8_size4_second7
#print axioms check15_8_size4_second7
#check check15_8_size5_second2
#print axioms check15_8_size5_second2
#check check15_8_size5_second3
#print axioms check15_8_size5_second3
#check check15_8_size5_second4
#print axioms check15_8_size5_second4
#check check15_8_size5_second5
#print axioms check15_8_size5_second5
#check check15_8_size5_second6
#print axioms check15_8_size5_second6
#check check15_8_size5_second7
#print axioms check15_8_size5_second7
#check check15_8_size5_second8
#print axioms check15_8_size5_second8
#check check15_8_size6_second3
#print axioms check15_8_size6_second3
#check check15_8_size6_second4
#print axioms check15_8_size6_second4
#check check15_8_size6_second5
#print axioms check15_8_size6_second5
#check check15_8_size6_second6
#print axioms check15_8_size6_second6
#check check15_8_size6_second7
#print axioms check15_8_size6_second7
#check check15_8_size6_second8
#print axioms check15_8_size6_second8

end D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch
