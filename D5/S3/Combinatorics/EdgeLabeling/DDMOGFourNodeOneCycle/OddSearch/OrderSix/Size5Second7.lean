/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/OrderSix/Size5Second7
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:helper-for-open-problem-resolution)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/OrderSix/Certificate.check15_orderSix; instance=D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/OrderSix/Size5Second7.check15_6_size5_second7
   digest: Length-fifteen checker rejection at order 6, first-group size 5 and second offset 7. -/

import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.FineShards
import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.MaskedTrace

/-! Length-fifteen exact covers and trace rejections for size 5, second offset 7. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option Elab.async false

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch

open private hasWitness15WithFirstWeightsBits_eq from D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.MaskedTrace

private def cover1 : List (List ℕ × List ℕ) :=
  [([1, 7, 8], [9, 13]), ([2, 4], [12]), ([3, 5], [14]), ([6, 15], [10, 11])]

private def cover2 : List (List ℕ × List ℕ) :=
  [([1, 7, 8], [10, 12]), ([2, 6], [14]), ([3, 4], [13]), ([5, 15], [9, 11])]

private def cover3 : List (List ℕ × List ℕ) :=
  [([1, 7, 9], [10, 13]), ([2, 3], [11]), ([4, 5], [15]), ([6, 14], [8, 12])]

private def cover4 : List (List ℕ × List ℕ) :=
  [([1, 7, 9], [10, 13]), ([2, 4], [12]), ([3, 6], [15]), ([5, 14], [8, 11])]

private def cover5 : List (List ℕ × List ℕ) :=
  [([1, 7, 10], [9, 15]), ([2, 4], [12]), ([3, 5], [14]), ([6, 13], [8, 11])]

private def cover6 : List (List ℕ × List ℕ) :=
  [([1, 7, 9], [11, 12]), ([2, 5], [13]), ([3, 6], [15]), ([4, 14], [8, 10])]

private def cover7 : List (List ℕ × List ℕ) :=
  [([1, 7, 11], [10, 15]), ([2, 6], [14]), ([3, 4], [13]), ([5, 12], [8, 9])]

private def knownCovers : List (List (List ℕ × List ℕ)) :=
  [cover1, cover2, cover3, cover4, cover5, cover6, cover7]

set_option maxHeartbeats 20000000 in
-- Enumerate the balanced unit covers for this shard.
private theorem complete : hasUnlisted15UnitCover 6 5 7 knownCovers = false := by
  decide +kernel

private def weights : List ℤ :=
  (offsets 6).flatMap fun (k : ℕ) => [(k : ℤ), -(k : ℤ)]

set_option maxHeartbeats 8000000 in
-- Replay all first signed weights and traces for this cover.
private theorem rejectCover1 : hasWitness15WithFirstWeights 6 cover1 weights = false := by
  refine (hasWitness15WithFirstWeightsBits_eq 6 cover1 weights).symm.trans ?_
  check_first_weights

set_option maxHeartbeats 8000000 in
-- Replay all first signed weights and traces for this cover.
private theorem rejectCover2 : hasWitness15WithFirstWeights 6 cover2 weights = false := by
  refine (hasWitness15WithFirstWeightsBits_eq 6 cover2 weights).symm.trans ?_
  check_first_weights

set_option maxHeartbeats 8000000 in
-- Replay all first signed weights and traces for this cover.
private theorem rejectCover3 : hasWitness15WithFirstWeights 6 cover3 weights = false := by
  refine (hasWitness15WithFirstWeightsBits_eq 6 cover3 weights).symm.trans ?_
  check_first_weights

set_option maxHeartbeats 8000000 in
-- Replay all first signed weights and traces for this cover.
private theorem rejectCover4 : hasWitness15WithFirstWeights 6 cover4 weights = false := by
  refine (hasWitness15WithFirstWeightsBits_eq 6 cover4 weights).symm.trans ?_
  check_first_weights

set_option maxHeartbeats 8000000 in
-- Replay all first signed weights and traces for this cover.
private theorem rejectCover5 : hasWitness15WithFirstWeights 6 cover5 weights = false := by
  refine (hasWitness15WithFirstWeightsBits_eq 6 cover5 weights).symm.trans ?_
  check_first_weights

set_option maxHeartbeats 8000000 in
-- Replay all first signed weights and traces for this cover.
private theorem rejectCover6 : hasWitness15WithFirstWeights 6 cover6 weights = false := by
  refine (hasWitness15WithFirstWeightsBits_eq 6 cover6 weights).symm.trans ?_
  check_first_weights

set_option maxHeartbeats 8000000 in
-- Replay all first signed weights and traces for this cover.
private theorem rejectCover7 : hasWitness15WithFirstWeights 6 cover7 weights = false := by
  refine (hasWitness15WithFirstWeightsBits_eq 6 cover7 weights).symm.trans ?_
  check_first_weights

/-- Reject the size-5 first group with second offset 7. -/
theorem check15_6_size5_second7 : hasWitness15InFirstGroup 6 5 7 = false := by
  apply reject15_of_unitCovers (by decide) (by decide) knownCovers complete
  intro gs hg k hk
  have reject : hasWitness15WithFirstWeights 6 gs weights = false := by
    simp only [knownCovers, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact rejectCover1
    · exact rejectCover2
    · exact rejectCover3
    · exact rejectCover4
    · exact rejectCover5
    · exact rejectCover6
    · exact rejectCover7
  cases gs with
  | nil => rfl
  | cons s rest =>
    unfold hasWitness15WithFirstWeights at reject ⊢
    simp only [List.map_cons] at reject ⊢
    apply List.any_eq_false.mpr
    intro w hw
    exact List.any_eq_false.mp reject w (List.mem_flatMap.mpr ⟨k, hk, hw⟩)

#print axioms check15_6_size5_second7

end D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch
