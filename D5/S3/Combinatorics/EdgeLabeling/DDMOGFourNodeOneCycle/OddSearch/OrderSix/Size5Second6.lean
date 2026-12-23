/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/OrderSix/Size5Second6
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:helper-for-open-problem-resolution)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/OrderSix/Certificate.check15_orderSix; instance=D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/OrderSix/Size5Second6.check15_6_size5_second6
   digest: Length-fifteen checker rejection at order 6, first-group size 5 and second offset 6. -/

import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.FineShards
import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.MaskedTrace

/-! Length-fifteen exact covers and trace rejections for size 5, second offset 6. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option Elab.async false

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch

open private hasWitness15WithFirstWeightsBits_eq from D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.MaskedTrace

private def cover1 : List (List ℕ × List ℕ) :=
  [([1, 6, 7], [8, 12]), ([2, 3], [11]), ([4, 5], [15]), ([9, 14], [10, 13])]

private def cover2 : List (List ℕ × List ℕ) :=
  [([1, 6, 8], [7, 14]), ([2, 3], [11]), ([4, 5], [15]), ([9, 13], [10, 12])]

private def cover3 : List (List ℕ × List ℕ) :=
  [([1, 6, 7], [9, 11]), ([2, 4], [12]), ([3, 5], [14]), ([8, 15], [10, 13])]

private def cover4 : List (List ℕ × List ℕ) :=
  [([1, 6, 9], [7, 15]), ([2, 4], [12]), ([3, 5], [14]), ([8, 13], [10, 11])]

private def cover5 : List (List ℕ × List ℕ) :=
  [([1, 6, 8], [10, 11]), ([2, 4], [12]), ([3, 5], [14]), ([7, 15], [9, 13])]

private def cover6 : List (List ℕ × List ℕ) :=
  [([1, 6, 10], [8, 15]), ([2, 4], [12]), ([3, 5], [14]), ([7, 13], [9, 11])]

private def cover7 : List (List ℕ × List ℕ) :=
  [([1, 6, 9], [10, 12]), ([2, 3], [11]), ([4, 5], [15]), ([7, 14], [8, 13])]

private def cover8 : List (List ℕ × List ℕ) :=
  [([1, 6, 9], [10, 12]), ([2, 7], [15]), ([3, 4], [13]), ([5, 14], [8, 11])]

private def cover9 : List (List ℕ × List ℕ) :=
  [([1, 6, 10], [9, 14]), ([2, 3], [11]), ([4, 5], [15]), ([7, 13], [8, 12])]

private def cover10 : List (List ℕ × List ℕ) :=
  [([1, 6, 10], [11, 12]), ([2, 7], [15]), ([3, 5], [14]), ([4, 13], [8, 9])]

private def cover11 : List (List ℕ × List ℕ) :=
  [([1, 6, 11], [10, 14]), ([2, 7], [15]), ([3, 4], [13]), ([5, 12], [8, 9])]

private def cover12 : List (List ℕ × List ℕ) :=
  [([1, 6, 13], [11, 15]), ([2, 4], [12]), ([3, 5], [14]), ([7, 10], [8, 9])]

private def cover13 : List (List ℕ × List ℕ) :=
  [([1, 6, 13], [12, 14]), ([2, 3], [11]), ([4, 5], [15]), ([7, 10], [8, 9])]

private def knownCovers : List (List (List ℕ × List ℕ)) :=
  [cover1, cover2, cover3, cover4, cover5, cover6, cover7, cover8, cover9, cover10, cover11, cover12, cover13]

set_option maxHeartbeats 20000000 in
-- Enumerate the balanced unit covers for this shard.
private theorem complete : hasUnlisted15UnitCover 6 5 6 knownCovers = false := by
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

set_option maxHeartbeats 8000000 in
-- Replay all first signed weights and traces for this cover.
private theorem rejectCover8 : hasWitness15WithFirstWeights 6 cover8 weights = false := by
  refine (hasWitness15WithFirstWeightsBits_eq 6 cover8 weights).symm.trans ?_
  check_first_weights

set_option maxHeartbeats 8000000 in
-- Replay all first signed weights and traces for this cover.
private theorem rejectCover9 : hasWitness15WithFirstWeights 6 cover9 weights = false := by
  refine (hasWitness15WithFirstWeightsBits_eq 6 cover9 weights).symm.trans ?_
  check_first_weights

set_option maxHeartbeats 8000000 in
-- Replay all first signed weights and traces for this cover.
private theorem rejectCover10 : hasWitness15WithFirstWeights 6 cover10 weights = false := by
  refine (hasWitness15WithFirstWeightsBits_eq 6 cover10 weights).symm.trans ?_
  check_first_weights

set_option maxHeartbeats 8000000 in
-- Replay all first signed weights and traces for this cover.
private theorem rejectCover11 : hasWitness15WithFirstWeights 6 cover11 weights = false := by
  refine (hasWitness15WithFirstWeightsBits_eq 6 cover11 weights).symm.trans ?_
  check_first_weights

set_option maxHeartbeats 8000000 in
-- Replay all first signed weights and traces for this cover.
private theorem rejectCover12 : hasWitness15WithFirstWeights 6 cover12 weights = false := by
  refine (hasWitness15WithFirstWeightsBits_eq 6 cover12 weights).symm.trans ?_
  check_first_weights

set_option maxHeartbeats 8000000 in
-- Replay all first signed weights and traces for this cover.
private theorem rejectCover13 : hasWitness15WithFirstWeights 6 cover13 weights = false := by
  refine (hasWitness15WithFirstWeightsBits_eq 6 cover13 weights).symm.trans ?_
  check_first_weights

/-- Reject the size-5 first group with second offset 6. -/
theorem check15_6_size5_second6 : hasWitness15InFirstGroup 6 5 6 = false := by
  apply reject15_of_unitCovers (by decide) (by decide) knownCovers complete
  intro gs hg k hk
  have reject : hasWitness15WithFirstWeights 6 gs weights = false := by
    simp only [knownCovers, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact rejectCover1
    · exact rejectCover2
    · exact rejectCover3
    · exact rejectCover4
    · exact rejectCover5
    · exact rejectCover6
    · exact rejectCover7
    · exact rejectCover8
    · exact rejectCover9
    · exact rejectCover10
    · exact rejectCover11
    · exact rejectCover12
    · exact rejectCover13
  cases gs with
  | nil => rfl
  | cons s rest =>
    unfold hasWitness15WithFirstWeights at reject ⊢
    simp only [List.map_cons] at reject ⊢
    apply List.any_eq_false.mpr
    intro w hw
    exact List.any_eq_false.mp reject w (List.mem_flatMap.mpr ⟨k, hk, hw⟩)

#print axioms check15_6_size5_second6

end D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch
