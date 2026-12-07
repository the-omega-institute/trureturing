/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/Certificate15LateSix
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:helper-for-open-problem-resolution)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/OrderFour/Certificate.check15_orderFour; instance=D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/Certificate15LateSix.check15_4_size6_second9
   digest: Length-fifteen checker rejections for the designated first-group shards. -/

import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.FineShards

/-! The late length-six first groups with second offset nine. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem check (n : Fin 2) :
    hasWitness15InPairResidue (4 + 2 * n.val) 6 9 1 0 = false :=
  (show ∀ i : Fin 2, hasWitness15InPairResidue (4 + 2 * i.val) 6 9 1 0 = false by
    decide +kernel) n

private theorem reject (n : Fin 2) : hasWitness15InFirstGroup (4 + 2 * n.val) 6 9 = false := by
  apply hasWitness15InFirstGroup_eq_false_of_pairResidues (modulus := 1) (by decide)
  intro r hr
  have hr0 : r = 0 := by omega
  subst r
  exact check n

theorem check15_4_size6_second9 : hasWitness15InFirstGroup 4 6 9 = false := reject 0
theorem check15_6_size6_second9 : hasWitness15InFirstGroup 6 6 9 = false := reject 1

end D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch
