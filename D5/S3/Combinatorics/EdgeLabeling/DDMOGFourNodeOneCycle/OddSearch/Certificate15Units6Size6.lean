import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.FineShards

/-! Length-fifteen certificates for size-six first groups at order six. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
set_option Elab.async false

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch

/-- Reject the size-six first group with second offset four. -/
theorem check15_6_size6_second4 : hasWitness15InFirstGroup 6 6 4 = false :=
  reject15_of_unitGroup (by decide) (by decide) (by decide +kernel)

/-- Reject the size-six first group with second offset five. -/
theorem check15_6_size6_second5 : hasWitness15InFirstGroup 6 6 5 = false :=
  reject15_of_unitGroup (by decide) (by decide) (by decide +kernel)

end D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch
