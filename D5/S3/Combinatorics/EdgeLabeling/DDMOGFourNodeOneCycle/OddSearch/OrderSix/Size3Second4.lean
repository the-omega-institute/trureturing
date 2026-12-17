/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/OrderSix/Size3Second4
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:helper-for-open-problem-resolution)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/OrderSix/Certificate.check15_orderSix; instance=D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/OrderSix/Size3Second4.check15_6_size3_second4
   digest: Length-fifteen checker rejection at order 6, first-group size 3 and second offset 4. -/

import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.FineShards
import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.MaskedTrace

/-! Length-fifteen exact covers and trace rejections for size 3, second offset 4. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option Elab.async false

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch

open private hasWitness15WithFirstWeightsBits_eq from D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.MaskedTrace

private def cover1 : List (List ℕ × List ℕ) :=
  [([1, 4], [11]), ([2, 5], [13]), ([3, 6, 7], [10, 12]), ([8, 15], [9, 14])]

private def cover2 : List (List ℕ × List ℕ) :=
  [([1, 4], [11]), ([2, 5], [13]), ([3, 6, 8], [9, 14]), ([7, 15], [10, 12])]

private def cover3 : List (List ℕ × List ℕ) :=
  [([1, 4], [11]), ([2, 5], [13]), ([3, 7, 8], [10, 14]), ([6, 15], [9, 12])]

private def cover4 : List (List ℕ × List ℕ) :=
  [([1, 4], [11]), ([2, 5], [13]), ([3, 7, 9], [10, 15]), ([6, 14], [8, 12])]

private def cover5 : List (List ℕ × List ℕ) :=
  [([1, 4], [11]), ([2, 5], [13]), ([3, 8, 12], [14, 15]), ([6, 10], [7, 9])]

private def cover6 : List (List ℕ × List ℕ) :=
  [([1, 4], [11]), ([2, 6], [14]), ([3, 5, 8], [7, 15]), ([9, 13], [10, 12])]

private def cover7 : List (List ℕ × List ℕ) :=
  [([1, 4], [11]), ([2, 6], [14]), ([3, 5, 7], [9, 12]), ([8, 15], [10, 13])]

private def cover8 : List (List ℕ × List ℕ) :=
  [([1, 4], [11]), ([2, 6], [14]), ([3, 5, 8], [9, 13]), ([7, 15], [10, 12])]

private def cover9 : List (List ℕ × List ℕ) :=
  [([1, 4], [11]), ([2, 6], [14]), ([3, 5, 8], [10, 12]), ([7, 15], [9, 13])]

private def cover10 : List (List ℕ × List ℕ) :=
  [([1, 4], [11]), ([2, 6], [14]), ([3, 5, 10], [9, 15]), ([7, 13], [8, 12])]

private def cover11 : List (List ℕ × List ℕ) :=
  [([1, 4], [11]), ([2, 6], [14]), ([3, 5, 13], [12, 15]), ([7, 10], [8, 9])]

private def cover12 : List (List ℕ × List ℕ) :=
  [([1, 4], [11]), ([2, 7], [15]), ([3, 5, 6], [8, 12]), ([9, 14], [10, 13])]

private def cover13 : List (List ℕ × List ℕ) :=
  [([1, 4], [11]), ([2, 7], [15]), ([3, 5, 9], [10, 13]), ([6, 14], [8, 12])]

private def cover14 : List (List ℕ × List ℕ) :=
  [([1, 4], [11]), ([2, 5, 7], [8, 12]), ([3, 6], [15]), ([9, 14], [10, 13])]

private def cover15 : List (List ℕ × List ℕ) :=
  [([1, 4], [11]), ([2, 5, 8], [7, 14]), ([3, 6], [15]), ([9, 13], [10, 12])]

private def cover16 : List (List ℕ × List ℕ) :=
  [([1, 4], [11]), ([2, 5, 9], [10, 12]), ([3, 6], [15]), ([7, 14], [8, 13])]

private def cover17 : List (List ℕ × List ℕ) :=
  [([1, 4], [11]), ([2, 5, 10], [9, 14]), ([3, 6], [15]), ([7, 13], [8, 12])]

private def cover18 : List (List ℕ × List ℕ) :=
  [([1, 4], [11]), ([2, 5, 13], [12, 14]), ([3, 6], [15]), ([7, 10], [8, 9])]

private def cover19 : List (List ℕ × List ℕ) :=
  [([1, 4], [11]), ([2, 6, 8], [7, 15]), ([3, 5], [14]), ([9, 13], [10, 12])]

private def cover20 : List (List ℕ × List ℕ) :=
  [([1, 4], [11]), ([2, 6, 7], [9, 12]), ([3, 5], [14]), ([8, 15], [10, 13])]

private def cover21 : List (List ℕ × List ℕ) :=
  [([1, 4], [11]), ([2, 6, 8], [9, 13]), ([3, 5], [14]), ([7, 15], [10, 12])]

private def cover22 : List (List ℕ × List ℕ) :=
  [([1, 4], [11]), ([2, 6, 8], [10, 12]), ([3, 5], [14]), ([7, 15], [9, 13])]

private def cover23 : List (List ℕ × List ℕ) :=
  [([1, 4], [11]), ([2, 6, 10], [9, 15]), ([3, 5], [14]), ([7, 13], [8, 12])]

private def cover24 : List (List ℕ × List ℕ) :=
  [([1, 4], [11]), ([2, 6, 13], [12, 15]), ([3, 5], [14]), ([7, 10], [8, 9])]

private def cover25 : List (List ℕ × List ℕ) :=
  [([1, 4], [11]), ([2, 7, 8], [10, 13]), ([3, 5], [14]), ([6, 15], [9, 12])]

private def cover26 : List (List ℕ × List ℕ) :=
  [([1, 4], [11]), ([2, 8, 9], [10, 15]), ([3, 5], [14]), ([6, 13], [7, 12])]

private def cover27 : List (List ℕ × List ℕ) :=
  [([1, 4], [11]), ([2, 8, 12], [13, 15]), ([3, 5], [14]), ([6, 10], [7, 9])]

private def cover28 : List (List ℕ × List ℕ) :=
  [([1, 4], [11]), ([2, 5], [13]), ([3, 6], [15]), ([7, 9, 14], [8, 10, 12])]

private def cover29 : List (List ℕ × List ℕ) :=
  [([1, 4], [11]), ([2, 7], [15]), ([3, 5], [14]), ([6, 10, 13], [8, 9, 12])]

private def knownCovers : List (List (List ℕ × List ℕ)) :=
  [cover1, cover2, cover3, cover4, cover5, cover6, cover7, cover8, cover9, cover10, cover11,
   cover12, cover13, cover14, cover15, cover16, cover17, cover18, cover19, cover20, cover21,
   cover22, cover23, cover24, cover25, cover26, cover27, cover28, cover29]

set_option maxHeartbeats 20000000 in
-- Enumerate the balanced unit covers for this shard.
private theorem complete : hasUnlisted15UnitCover 6 3 4 knownCovers = false := by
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

set_option maxHeartbeats 8000000 in
-- Replay all first signed weights and traces for this cover.
private theorem rejectCover14 : hasWitness15WithFirstWeights 6 cover14 weights = false := by
  refine (hasWitness15WithFirstWeightsBits_eq 6 cover14 weights).symm.trans ?_
  check_first_weights

set_option maxHeartbeats 8000000 in
-- Replay all first signed weights and traces for this cover.
private theorem rejectCover15 : hasWitness15WithFirstWeights 6 cover15 weights = false := by
  refine (hasWitness15WithFirstWeightsBits_eq 6 cover15 weights).symm.trans ?_
  check_first_weights

set_option maxHeartbeats 8000000 in
-- Replay all first signed weights and traces for this cover.
private theorem rejectCover16 : hasWitness15WithFirstWeights 6 cover16 weights = false := by
  refine (hasWitness15WithFirstWeightsBits_eq 6 cover16 weights).symm.trans ?_
  check_first_weights

set_option maxHeartbeats 8000000 in
-- Replay all first signed weights and traces for this cover.
private theorem rejectCover17 : hasWitness15WithFirstWeights 6 cover17 weights = false := by
  refine (hasWitness15WithFirstWeightsBits_eq 6 cover17 weights).symm.trans ?_
  check_first_weights

set_option maxHeartbeats 8000000 in
-- Replay all first signed weights and traces for this cover.
private theorem rejectCover18 : hasWitness15WithFirstWeights 6 cover18 weights = false := by
  refine (hasWitness15WithFirstWeightsBits_eq 6 cover18 weights).symm.trans ?_
  check_first_weights

set_option maxHeartbeats 8000000 in
-- Replay all first signed weights and traces for this cover.
private theorem rejectCover19 : hasWitness15WithFirstWeights 6 cover19 weights = false := by
  refine (hasWitness15WithFirstWeightsBits_eq 6 cover19 weights).symm.trans ?_
  check_first_weights

set_option maxHeartbeats 8000000 in
-- Replay all first signed weights and traces for this cover.
private theorem rejectCover20 : hasWitness15WithFirstWeights 6 cover20 weights = false := by
  refine (hasWitness15WithFirstWeightsBits_eq 6 cover20 weights).symm.trans ?_
  check_first_weights

set_option maxHeartbeats 8000000 in
-- Replay all first signed weights and traces for this cover.
private theorem rejectCover21 : hasWitness15WithFirstWeights 6 cover21 weights = false := by
  refine (hasWitness15WithFirstWeightsBits_eq 6 cover21 weights).symm.trans ?_
  check_first_weights

set_option maxHeartbeats 8000000 in
-- Replay all first signed weights and traces for this cover.
private theorem rejectCover22 : hasWitness15WithFirstWeights 6 cover22 weights = false := by
  refine (hasWitness15WithFirstWeightsBits_eq 6 cover22 weights).symm.trans ?_
  check_first_weights

set_option maxHeartbeats 8000000 in
-- Replay all first signed weights and traces for this cover.
private theorem rejectCover23 : hasWitness15WithFirstWeights 6 cover23 weights = false := by
  refine (hasWitness15WithFirstWeightsBits_eq 6 cover23 weights).symm.trans ?_
  check_first_weights

set_option maxHeartbeats 8000000 in
-- Replay all first signed weights and traces for this cover.
private theorem rejectCover24 : hasWitness15WithFirstWeights 6 cover24 weights = false := by
  refine (hasWitness15WithFirstWeightsBits_eq 6 cover24 weights).symm.trans ?_
  check_first_weights

set_option maxHeartbeats 8000000 in
-- Replay all first signed weights and traces for this cover.
private theorem rejectCover25 : hasWitness15WithFirstWeights 6 cover25 weights = false := by
  refine (hasWitness15WithFirstWeightsBits_eq 6 cover25 weights).symm.trans ?_
  check_first_weights

set_option maxHeartbeats 8000000 in
-- Replay all first signed weights and traces for this cover.
private theorem rejectCover26 : hasWitness15WithFirstWeights 6 cover26 weights = false := by
  refine (hasWitness15WithFirstWeightsBits_eq 6 cover26 weights).symm.trans ?_
  check_first_weights

set_option maxHeartbeats 8000000 in
-- Replay all first signed weights and traces for this cover.
private theorem rejectCover27 : hasWitness15WithFirstWeights 6 cover27 weights = false := by
  refine (hasWitness15WithFirstWeightsBits_eq 6 cover27 weights).symm.trans ?_
  check_first_weights

set_option maxHeartbeats 8000000 in
-- Replay all first signed weights and traces for this cover.
private theorem rejectCover28 : hasWitness15WithFirstWeights 6 cover28 weights = false := by
  refine (hasWitness15WithFirstWeightsBits_eq 6 cover28 weights).symm.trans ?_
  check_first_weights

set_option maxHeartbeats 8000000 in
-- Replay all first signed weights and traces for this cover.
private theorem rejectCover29 : hasWitness15WithFirstWeights 6 cover29 weights = false := by
  refine (hasWitness15WithFirstWeightsBits_eq 6 cover29 weights).symm.trans ?_
  check_first_weights

/-- Reject the size-3 first group with second offset 4. -/
theorem check15_6_size3_second4 : hasWitness15InFirstGroup 6 3 4 = false := by
  apply reject15_of_unitCovers (by decide) (by decide) knownCovers complete
  intro gs hg k hk
  have reject : hasWitness15WithFirstWeights 6 gs weights = false := by
    simp only [knownCovers, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · exact rejectCover14
    · exact rejectCover15
    · exact rejectCover16
    · exact rejectCover17
    · exact rejectCover18
    · exact rejectCover19
    · exact rejectCover20
    · exact rejectCover21
    · exact rejectCover22
    · exact rejectCover23
    · exact rejectCover24
    · exact rejectCover25
    · exact rejectCover26
    · exact rejectCover27
    · exact rejectCover28
    · exact rejectCover29
  cases gs with
  | nil => rfl
  | cons s rest =>
    unfold hasWitness15WithFirstWeights at reject ⊢
    simp only [List.map_cons] at reject ⊢
    apply List.any_eq_false.mpr
    intro w hw
    exact List.any_eq_false.mp reject w (List.mem_flatMap.mpr ⟨k, hk, hw⟩)

#print axioms check15_6_size3_second4

end D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch
