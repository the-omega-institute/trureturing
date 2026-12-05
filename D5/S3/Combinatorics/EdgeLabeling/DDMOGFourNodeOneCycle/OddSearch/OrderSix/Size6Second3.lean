import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.FineShards

/-! Length-fifteen exact covers and trace rejections for size 6, second offset 3. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option Elab.async false

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch

set_option maxHeartbeats 20000000 in
/-- Reject the size-6 first group with second offset 3. -/
theorem check15_6_size6_second3 : hasWitness15InFirstGroup 6 6 3 = false :=
  reject15_of_unitCovers (by decide) (by decide) [] (by decide +kernel)
    (by simp)

#print axioms check15_6_size6_second3

end D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch
