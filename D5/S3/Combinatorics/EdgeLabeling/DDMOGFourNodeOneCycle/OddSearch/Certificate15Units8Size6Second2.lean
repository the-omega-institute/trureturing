import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.FineShards

/-! Length-fifteen certificates split into batches of first-group tails. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
set_option Elab.async false

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch

private def tails := (List.range' 3 13).sublistsLen 4
private def batches := [tails.take 100, (tails.drop 100).take 100,
  (tails.drop 200).take 100, (tails.drop 300).take 100,
  (tails.drop 400).take 100, (tails.drop 500).take 100,
  (tails.drop 600).take 100, tails.drop 700]

/-- Reject the size-six first group with second offset two. -/
theorem check15_8_size6_second2 : hasWitness15InFirstGroup 8 6 2 = false := by
  apply reject15_of_unitTailBatches (by decide) (by decide) batches
  · decide +kernel
  · intro batch h
    simp only [batches, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

#check check15_8_size6_second2
#print axioms check15_8_size6_second2

end D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch
