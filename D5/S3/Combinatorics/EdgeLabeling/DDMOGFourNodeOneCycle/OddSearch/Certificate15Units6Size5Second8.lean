/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/Certificate15Units6Size5Second8
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:helper-for-open-problem-resolution)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/OrderSix/Certificate.check15_orderSix; instance=D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/Certificate15Units6Size5Second8.check15_6_size5_second8
   digest: Length-fifteen checker rejection at order 6, first-group size 5 and second offset 8. -/

import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.FineShards
import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.MaskedTrace

/-! Length-fifteen certificates split by balanced cover and first signed weight. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
set_option Elab.async false

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch

open private hasWitness15WithFirstWeightsBits_eq from D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.MaskedTrace

private def cover1 : List (List ℕ × List ℕ) :=
  [([1, 8, 9], [10, 14]), ([2, 3], [11]), ([4, 5], [15]), ([6, 13], [7, 12])]

private def cover2 : List (List ℕ × List ℕ) :=
  [([1, 8, 9], [10, 14]), ([2, 4], [12]), ([3, 6], [15]), ([5, 13], [7, 11])]

private def cover3 : List (List ℕ × List ℕ) :=
  [([1, 8, 9], [10, 14]), ([2, 7], [15]), ([3, 4], [13]), ([5, 12], [6, 11])]

private def cover4 : List (List ℕ × List ℕ) :=
  [([1, 8, 9], [11, 13]), ([2, 7], [15]), ([3, 5], [14]), ([4, 12], [6, 10])]

private def cover5 : List (List ℕ × List ℕ) :=
  [([1, 8, 10], [11, 14]), ([2, 5], [13]), ([3, 6], [15]), ([4, 12], [7, 9])]

private def cover6 : List (List ℕ × List ℕ) :=
  [([1, 8, 10], [12, 13]), ([2, 7], [15]), ([3, 5], [14]), ([4, 11], [6, 9])]

private def cover7 : List (List ℕ × List ℕ) :=
  [([1, 8, 11], [12, 14]), ([2, 7], [15]), ([3, 4], [13]), ([5, 10], [6, 9])]

private def cover8 : List (List ℕ × List ℕ) :=
  [([1, 8, 12], [13, 14]), ([2, 3], [11]), ([4, 5], [15]), ([6, 10], [7, 9])]

private def covers5_8 : List (List (List ℕ × List ℕ)) :=
  [cover1, cover2, cover3, cover4, cover5, cover6, cover7, cover8]

private theorem completeCovers : hasUnlisted15UnitCover 6 5 8 covers5_8 = false := by
  decide +kernel

private theorem rejectCover1 (k : ℕ) (hk : k ∈ offsets 6) :
    hasWitness15WithFirstWeights 6 cover1 [(k : ℤ), -(k : ℤ)] = false := by
  refine (hasWitness15WithFirstWeightsBits_eq 6 cover1 [(k : ℤ), -(k : ℤ)]).symm.trans ?_
  have bounds := List.mem_range'_1.mp (show k ∈ List.range' 1 _ from hk)
  have inRange : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rcases inRange with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem rejectCover2 (k : ℕ) (hk : k ∈ offsets 6) :
    hasWitness15WithFirstWeights 6 cover2 [(k : ℤ), -(k : ℤ)] = false := by
  refine (hasWitness15WithFirstWeightsBits_eq 6 cover2 [(k : ℤ), -(k : ℤ)]).symm.trans ?_
  have bounds := List.mem_range'_1.mp (show k ∈ List.range' 1 _ from hk)
  have inRange : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rcases inRange with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem rejectCover3 (k : ℕ) (hk : k ∈ offsets 6) :
    hasWitness15WithFirstWeights 6 cover3 [(k : ℤ), -(k : ℤ)] = false := by
  refine (hasWitness15WithFirstWeightsBits_eq 6 cover3 [(k : ℤ), -(k : ℤ)]).symm.trans ?_
  have bounds := List.mem_range'_1.mp (show k ∈ List.range' 1 _ from hk)
  have inRange : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rcases inRange with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem rejectCover4 (k : ℕ) (hk : k ∈ offsets 6) :
    hasWitness15WithFirstWeights 6 cover4 [(k : ℤ), -(k : ℤ)] = false := by
  refine (hasWitness15WithFirstWeightsBits_eq 6 cover4 [(k : ℤ), -(k : ℤ)]).symm.trans ?_
  have bounds := List.mem_range'_1.mp (show k ∈ List.range' 1 _ from hk)
  have inRange : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rcases inRange with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem rejectCover5 (k : ℕ) (hk : k ∈ offsets 6) :
    hasWitness15WithFirstWeights 6 cover5 [(k : ℤ), -(k : ℤ)] = false := by
  refine (hasWitness15WithFirstWeightsBits_eq 6 cover5 [(k : ℤ), -(k : ℤ)]).symm.trans ?_
  have bounds := List.mem_range'_1.mp (show k ∈ List.range' 1 _ from hk)
  have inRange : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rcases inRange with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem rejectCover6 (k : ℕ) (hk : k ∈ offsets 6) :
    hasWitness15WithFirstWeights 6 cover6 [(k : ℤ), -(k : ℤ)] = false := by
  refine (hasWitness15WithFirstWeightsBits_eq 6 cover6 [(k : ℤ), -(k : ℤ)]).symm.trans ?_
  have bounds := List.mem_range'_1.mp (show k ∈ List.range' 1 _ from hk)
  have inRange : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rcases inRange with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem rejectCover7 (k : ℕ) (hk : k ∈ offsets 6) :
    hasWitness15WithFirstWeights 6 cover7 [(k : ℤ), -(k : ℤ)] = false := by
  refine (hasWitness15WithFirstWeightsBits_eq 6 cover7 [(k : ℤ), -(k : ℤ)]).symm.trans ?_
  have bounds := List.mem_range'_1.mp (show k ∈ List.range' 1 _ from hk)
  have inRange : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rcases inRange with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem rejectCover8 (k : ℕ) (hk : k ∈ offsets 6) :
    hasWitness15WithFirstWeights 6 cover8 [(k : ℤ), -(k : ℤ)] = false := by
  refine (hasWitness15WithFirstWeightsBits_eq 6 cover8 [(k : ℤ), -(k : ℤ)]).symm.trans ?_
  have bounds := List.mem_range'_1.mp (show k ∈ List.range' 1 _ from hk)
  have inRange : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rcases inRange with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-- Reject the size-5 first group with second offset 8. -/
theorem check15_6_size5_second8 : hasWitness15InFirstGroup 6 5 8 = false := by
  apply reject15_of_unitCovers (by decide) (by decide) covers5_8 completeCovers
  intro groups hg k hk
  simp only [covers5_8, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rejectCover1 k hk
  · exact rejectCover2 k hk
  · exact rejectCover3 k hk
  · exact rejectCover4 k hk
  · exact rejectCover5 k hk
  · exact rejectCover6 k hk
  · exact rejectCover7 k hk
  · exact rejectCover8 k hk

#check check15_6_size5_second8
#print axioms check15_6_size5_second8

end D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch
