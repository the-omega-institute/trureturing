import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.FineShards

/-! Length-fifteen certificates for order six using the unit-imbalance budget. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch

theorem check15_6_size4_second4 : hasWitness15InFirstGroup 6 4 4 = false :=
  reject15_of_unitGroup (by decide) (by decide) (by decide +kernel)

theorem check15_6_size4_second5 : hasWitness15InFirstGroup 6 4 5 = false :=
  reject15_of_unitGroup (by decide) (by decide) (by decide +kernel)

theorem check15_6_size4_second6 : hasWitness15InFirstGroup 6 4 6 = false :=
  reject15_of_unitGroup (by decide) (by decide) (by decide +kernel)

theorem check15_6_size4_second7 : hasWitness15InFirstGroup 6 4 7 = false :=
  reject15_of_unitGroup (by decide) (by decide) (by decide +kernel)

theorem check15_6_size5_second8 : hasWitness15InFirstGroup 6 5 8 = false :=
  reject15_of_unitGroup (by decide) (by decide) (by decide +kernel)

theorem check15_6_size5_second9 : hasWitness15InFirstGroup 6 5 9 = false :=
  reject15_of_unitGroup (by decide) (by decide) (by decide +kernel)

theorem check15_6_size5_second10 : hasWitness15InFirstGroup 6 5 10 = false :=
  reject15_of_unitGroup (by decide) (by decide) (by decide +kernel)

theorem check15_6_size6_second6 : hasWitness15InFirstGroup 6 6 6 = false :=
  reject15_of_unitGroup (by decide) (by decide) (by decide +kernel)

theorem check15_6_size6_second7 : hasWitness15InFirstGroup 6 6 7 = false :=
  reject15_of_unitGroup (by decide) (by decide) (by decide +kernel)

theorem check15_6_size6_second8 : hasWitness15InFirstGroup 6 6 8 = false :=
  reject15_of_unitGroup (by decide) (by decide) (by decide +kernel)

#print axioms check15_6_size6_second6

end D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch
