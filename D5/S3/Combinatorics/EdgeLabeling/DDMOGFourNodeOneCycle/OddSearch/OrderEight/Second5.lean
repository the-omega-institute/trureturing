/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/OrderEight/Second5
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:helper-for-open-problem-resolution)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/OrderEight/Certificate.check15_orderEight; instance=D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/OrderEight/Second5.check15_8_size3_second5
   digest: Length-fifteen checker rejection at order 8, first-group size 3 and second offset 5. -/

import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderEight.FirstTriple
import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.Certificate15Units8Size3
import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.MaskedTrace

/-! Length-fifteen trace rejections for the order-eight first triple with second offset 5. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option Elab.async false

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch

open private hasWitness15WithFirstWeightsBits_eq from D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.MaskedTrace

open OrderEight (rows5 rows5_exact)

private def signedWeights : List ℤ :=
  (offsets 8).flatMap fun (k : ℕ) => [(k : ℤ), -(k : ℤ)]

set_option maxHeartbeats 16000000 in
-- Replay all signed weights and traces for this cover in the kernel.
private theorem rejectRow1 :
    hasWitness15WithFirstWeights 8 rows5[0]! signedWeights = false := by
  refine (hasWitness15WithFirstWeightsBits_eq 8 rows5[0]! signedWeights).symm.trans ?_
  check_first_weights

set_option maxHeartbeats 16000000 in
-- Replay all signed weights and traces for this cover in the kernel.
private theorem rejectRow2 :
    hasWitness15WithFirstWeights 8 rows5[1]! signedWeights = false := by
  refine (hasWitness15WithFirstWeightsBits_eq 8 rows5[1]! signedWeights).symm.trans ?_
  check_first_weights

set_option maxHeartbeats 16000000 in
-- Replay all signed weights and traces for this cover in the kernel.
private theorem rejectRow3 :
    hasWitness15WithFirstWeights 8 rows5[2]! signedWeights = false := by
  refine (hasWitness15WithFirstWeightsBits_eq 8 rows5[2]! signedWeights).symm.trans ?_
  check_first_weights

set_option maxHeartbeats 16000000 in
-- Replay all signed weights and traces for this cover in the kernel.
private theorem rejectRow4 :
    hasWitness15WithFirstWeights 8 rows5[3]! signedWeights = false := by
  refine (hasWitness15WithFirstWeightsBits_eq 8 rows5[3]! signedWeights).symm.trans ?_
  check_first_weights

set_option maxHeartbeats 16000000 in
-- Replay all signed weights and traces for this cover in the kernel.
private theorem rejectRow5 :
    hasWitness15WithFirstWeights 8 rows5[4]! signedWeights = false := by
  refine (hasWitness15WithFirstWeightsBits_eq 8 rows5[4]! signedWeights).symm.trans ?_
  check_first_weights

set_option maxHeartbeats 16000000 in
-- Replay all signed weights and traces for this cover in the kernel.
private theorem rejectRow6 :
    hasWitness15WithFirstWeights 8 rows5[5]! signedWeights = false := by
  refine (hasWitness15WithFirstWeightsBits_eq 8 rows5[5]! signedWeights).symm.trans ?_
  check_first_weights

/-- Reject the size-three first group with second offset 5. -/
theorem check15_8_size3_second5 : hasWitness15InFirstGroup 8 3 5 = false := by
  apply reject15_orderEight_firstTriple (by decide)
  intro gs hg k hk
  have reject : hasWitness15WithFirstWeights 8 gs signedWeights = false := by
    have listed := rows5_exact.mem_iff.mp hg
    simp only [rows5, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rejectRow1
    · exact rejectRow2
    · exact rejectRow3
    · exact rejectRow4
    · exact rejectRow5
    · exact rejectRow6
  cases gs with
  | nil => rfl
  | cons s rest =>
    unfold hasWitness15WithFirstWeights at reject ⊢
    simp only [List.map_cons] at reject ⊢
    apply List.any_eq_false.mpr
    intro w hw
    have hwAll : w ∈ signedWeights := by
      unfold signedWeights
      exact List.mem_flatMap.mpr ⟨k, hk, hw⟩
    exact List.any_eq_false.mp reject w hwAll

#print axioms check15_8_size3_second5

end D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch
