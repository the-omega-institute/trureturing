/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/RowsPart10
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/RowsPart10.holo_row_code170_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes160Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code170_index000 :
    HoloNaturalRow directData (170 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 170 0 25 (sortPair 0 25) 1
  · change directData.holoMaps[170]!.pairNumbers[0]! = 25
    rw [holo_numbers_code170]
    decide
  · exact row_decode_of_list_query directData 25 (sortPair 0 25) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 25) 0 0 10 10 170
      masks000 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[170]!.signs[0]! = 1
    rw [holo_signs_code170]
    decide
  · exact Or.inl rfl

theorem holo_row_code170_index001 :
    HoloNaturalRow directData (170 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 170 1 154 (sortPair 2 23) 1
  · change directData.holoMaps[170]!.pairNumbers[1]! = 154
    rw [holo_numbers_code170]
    decide
  · exact row_decode_of_list_query directData 154 (sortPair 2 23) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 23) 8 8 2 2 170
      masks002 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[170]!.signs[1]! = 1
    rw [holo_signs_code170]
    decide
  · exact Or.inl rfl

theorem holo_row_code170_index002 :
    HoloNaturalRow directData (170 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 170 2 408 (sortPair 6 27) 1
  · change directData.holoMaps[170]!.pairNumbers[2]! = 408
    rw [holo_numbers_code170]
    decide
  · exact row_decode_of_list_query directData 408 (sortPair 6 27) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 27) 12 8 6 2 170
      masks006 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[170]!.signs[2]! = 1
    rw [holo_signs_code170]
    decide
  · exact Or.inl rfl

theorem holo_row_code170_index003 :
    HoloNaturalRow directData (170 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 170 3 643 (sortPair 10 28) 1
  · change directData.holoMaps[170]!.pairNumbers[3]! = 643
    rw [holo_numbers_code170]
    decide
  · exact row_decode_of_list_query directData 643 (sortPair 10 28) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 28) 12 12 6 6 170
      masks010 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[170]!.signs[3]! = 1
    rw [holo_signs_code170]
    decide
  · exact Or.inl rfl

theorem holo_row_code170_index004 :
    HoloNaturalRow directData (170 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 170 4 862 (sortPair 14 29) 1
  · change directData.holoMaps[170]!.pairNumbers[4]! = 862
    rw [holo_numbers_code170]
    decide
  · exact row_decode_of_list_query directData 862 (sortPair 14 29) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 29) 8 12 2 6 170
      masks014 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[170]!.signs[4]! = 1
    rw [holo_signs_code170]
    decide
  · exact Or.inl rfl

theorem holo_row_code170_index005 :
    HoloNaturalRow directData (170 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 170 5 1878 (sortPair 39 45) 1
  · change directData.holoMaps[170]!.pairNumbers[5]! = 1878
    rw [holo_numbers_code170]
    decide
  · exact row_decode_of_list_query directData 1878 (sortPair 39 45) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 39 45) 9 8 3 2 170
      masks039 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[170]!.signs[5]! = 1
    rw [holo_signs_code170]
    decide
  · exact Or.inl rfl

theorem holo_row_code170_index006 :
    HoloNaturalRow directData (170 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 170 6 2113 (sortPair 49 55) 1
  · change directData.holoMaps[170]!.pairNumbers[6]! = 2113
    rw [holo_numbers_code170]
    decide
  · exact row_decode_of_list_query directData 2113 (sortPair 49 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 49 55) 9 9 3 3 170
      masks049 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[170]!.signs[6]! = 1
    rw [holo_signs_code170]
    decide
  · exact Or.inl rfl

theorem holo_row_code170_index007 :
    HoloNaturalRow directData (170 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 170 7 2248 (sortPair 59 65) 1
  · change directData.holoMaps[170]!.pairNumbers[7]! = 2248
    rw [holo_numbers_code170]
    decide
  · exact row_decode_of_list_query directData 2248 (sortPair 59 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 59 65) 8 9 2 3 170
      masks059 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[170]!.signs[7]! = 1
    rw [holo_signs_code170]
    decide
  · exact Or.inl rfl

theorem holo_row_code170_index008 :
    HoloNaturalRow directData (170 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 170 8 92 (sortPair 1 26) (-1)
  · change directData.holoMaps[170]!.pairNumbers[8]! = 92
    rw [holo_numbers_code170]
    decide
  · exact row_decode_of_list_query directData 92 (sortPair 1 26) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 26) 8 0 2 10 170
      masks001 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[170]!.signs[8]! = (-1)
    rw [holo_signs_code170]
    decide
  · exact Or.inr rfl

theorem holo_row_code170_index009 :
    HoloNaturalRow directData (170 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 170 9 219 (sortPair 3 24) (-1)
  · change directData.holoMaps[170]!.pairNumbers[9]! = 219
    rw [holo_numbers_code170]
    decide
  · exact row_decode_of_list_query directData 219 (sortPair 3 24) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 24) 0 8 10 2 170
      masks003 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[170]!.signs[9]! = (-1)
    rw [holo_signs_code170]
    decide
  · exact Or.inr rfl

theorem holo_row_code170_index010 :
    HoloNaturalRow directData (170 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 170 10 968 (sortPair 16 32) (-1)
  · change directData.holoMaps[170]!.pairNumbers[10]! = 968
    rw [holo_numbers_code170]
    decide
  · exact row_decode_of_list_query directData 968 (sortPair 16 32) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 16 32) 2 0 8 10 170
      masks016 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[170]!.signs[10]! = (-1)
    rw [holo_signs_code170]
    decide
  · exact Or.inr rfl

theorem holo_row_code170_index011 :
    HoloNaturalRow directData (170 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 170 11 1065 (sortPair 18 30) (-1)
  · change directData.holoMaps[170]!.pairNumbers[11]! = 1065
    rw [holo_numbers_code170]
    decide
  · exact row_decode_of_list_query directData 1065 (sortPair 18 30) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 18 30) 10 8 0 2 170
      masks018 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[170]!.signs[11]! = (-1)
    rw [holo_signs_code170]
    decide
  · exact Or.inr rfl

theorem holo_row_code170_index012 :
    HoloNaturalRow directData (170 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 170 12 1019 (sortPair 17 33) 1
  · change directData.holoMaps[170]!.pairNumbers[12]! = 1019
    rw [holo_numbers_code170]
    decide
  · exact row_decode_of_list_query directData 1019 (sortPair 17 33) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 17 33) 10 0 0 10 170
      masks017 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[170]!.signs[12]! = 1
    rw [holo_signs_code170]
    decide
  · exact Or.inl rfl

theorem holo_row_code170_index013 :
    HoloNaturalRow directData (170 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 170 13 1114 (sortPair 19 31) 1
  · change directData.holoMaps[170]!.pairNumbers[13]! = 1114
    rw [holo_numbers_code170]
    decide
  · exact row_decode_of_list_query directData 1114 (sortPair 19 31) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 19 31) 2 8 8 2 170
      masks019 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[170]!.signs[13]! = 1
    rw [holo_signs_code170]
    decide
  · exact Or.inl rfl

theorem holo_rows_code170 :
    ∀ i : Fin ((holoCoordinates directData).gram 170).dimension,
      HoloRowSound directData (170 : Fin 256) i := by
  apply holo_rows_of_natural directData 170 14 holo_dimension_code170
  intro j
  fin_cases j
  · exact holo_row_code170_index000
  · exact holo_row_code170_index001
  · exact holo_row_code170_index002
  · exact holo_row_code170_index003
  · exact holo_row_code170_index004
  · exact holo_row_code170_index005
  · exact holo_row_code170_index006
  · exact holo_row_code170_index007
  · exact holo_row_code170_index008
  · exact holo_row_code170_index009
  · exact holo_row_code170_index010
  · exact holo_row_code170_index011
  · exact holo_row_code170_index012
  · exact holo_row_code170_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code170_index000 :
    MixedNaturalRow directData (170 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 170 0 25 (0,25) 1
  · change directData.mixedMaps[170]!.pairNumbers[0]! = 25
    rw [mixed_numbers_code170]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (0,25) 0 0 10 10 170
      masks000 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[170]!.signs[0]! = 1
    rw [mixed_signs_code170]
    decide
  · exact Or.inl rfl

theorem mixed_row_code170_index001 :
    MixedNaturalRow directData (170 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 170 1 157 (2,23) 1
  · change directData.mixedMaps[170]!.pairNumbers[1]! = 157
    rw [mixed_numbers_code170]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (2,23) 8 8 2 2 170
      masks002 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[170]!.signs[1]! = 1
    rw [mixed_signs_code170]
    decide
  · exact Or.inl rfl

theorem mixed_row_code170_index002 :
    MixedNaturalRow directData (170 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 170 2 429 (6,27) 1
  · change directData.mixedMaps[170]!.pairNumbers[2]! = 429
    rw [mixed_numbers_code170]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (6,27) 12 8 6 2 170
      masks006 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[170]!.signs[2]! = 1
    rw [mixed_signs_code170]
    decide
  · exact Or.inl rfl

theorem mixed_row_code170_index003 :
    MixedNaturalRow directData (170 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 170 3 698 (10,28) 1
  · change directData.mixedMaps[170]!.pairNumbers[3]! = 698
    rw [mixed_numbers_code170]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (10,28) 12 12 6 6 170
      masks010 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[170]!.signs[3]! = 1
    rw [mixed_signs_code170]
    decide
  · exact Or.inl rfl

theorem mixed_row_code170_index004 :
    MixedNaturalRow directData (170 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 170 4 967 (14,29) 1
  · change directData.mixedMaps[170]!.pairNumbers[4]! = 967
    rw [mixed_numbers_code170]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (14,29) 8 12 2 6 170
      masks014 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[170]!.signs[4]! = 1
    rw [mixed_signs_code170]
    decide
  · exact Or.inl rfl

theorem mixed_row_code170_index005 :
    MixedNaturalRow directData (170 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 170 5 2658 (39,45) 1
  · change directData.mixedMaps[170]!.pairNumbers[5]! = 2658
    rw [mixed_numbers_code170]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (39,45) 9 8 3 2 170
      masks039 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[170]!.signs[5]! = 1
    rw [mixed_signs_code170]
    decide
  · exact Or.inl rfl

theorem mixed_row_code170_index006 :
    MixedNaturalRow directData (170 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 170 6 3338 (49,55) 1
  · change directData.mixedMaps[170]!.pairNumbers[6]! = 3338
    rw [mixed_numbers_code170]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (49,55) 9 9 3 3 170
      masks049 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[170]!.signs[6]! = 1
    rw [mixed_signs_code170]
    decide
  · exact Or.inl rfl

theorem mixed_row_code170_index007 :
    MixedNaturalRow directData (170 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 170 7 4018 (59,65) 1
  · change directData.mixedMaps[170]!.pairNumbers[7]! = 4018
    rw [mixed_numbers_code170]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (59,65) 8 9 2 3 170
      masks059 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[170]!.signs[7]! = 1
    rw [mixed_signs_code170]
    decide
  · exact Or.inl rfl

theorem mixed_row_code170_index008 :
    MixedNaturalRow directData (170 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 170 8 93 (1,26) (-1)
  · change directData.mixedMaps[170]!.pairNumbers[8]! = 93
    rw [mixed_numbers_code170]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (1,26) 8 0 2 10 170
      masks001 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[170]!.signs[8]! = (-1)
    rw [mixed_signs_code170]
    decide
  · exact Or.inr rfl

theorem mixed_row_code170_index009 :
    MixedNaturalRow directData (170 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 170 9 225 (3,24) (-1)
  · change directData.mixedMaps[170]!.pairNumbers[9]! = 225
    rw [mixed_numbers_code170]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (3,24) 0 8 10 2 170
      masks003 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[170]!.signs[9]! = (-1)
    rw [mixed_signs_code170]
    decide
  · exact Or.inr rfl

theorem mixed_row_code170_index010 :
    MixedNaturalRow directData (170 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 170 10 1543 (23,2) 1
  · change directData.mixedMaps[170]!.pairNumbers[10]! = 1543
    rw [mixed_numbers_code170]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (23,2) 2 2 8 8 170
      masks023 masks002 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[170]!.signs[10]! = 1
    rw [mixed_signs_code170]
    decide
  · exact Or.inl rfl

theorem mixed_row_code170_index011 :
    MixedNaturalRow directData (170 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 170 11 1815 (27,6) 1
  · change directData.mixedMaps[170]!.pairNumbers[11]! = 1815
    rw [mixed_numbers_code170]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (27,6) 6 2 12 8 170
      masks027 masks006 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[170]!.signs[11]! = 1
    rw [mixed_signs_code170]
    decide
  · exact Or.inl rfl

theorem mixed_row_code170_index012 :
    MixedNaturalRow directData (170 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 170 12 1886 (28,10) 1
  · change directData.mixedMaps[170]!.pairNumbers[12]! = 1886
    rw [mixed_numbers_code170]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (28,10) 6 6 12 12 170
      masks028 masks010 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[170]!.signs[12]! = 1
    rw [mixed_signs_code170]
    decide
  · exact Or.inl rfl

theorem mixed_row_code170_index013 :
    MixedNaturalRow directData (170 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 170 13 1957 (29,14) 1
  · change directData.mixedMaps[170]!.pairNumbers[13]! = 1957
    rw [mixed_numbers_code170]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (29,14) 2 6 8 12 170
      masks029 masks014 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[170]!.signs[13]! = 1
    rw [mixed_signs_code170]
    decide
  · exact Or.inl rfl

theorem mixed_row_code170_index014 :
    MixedNaturalRow directData (170 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 170 14 3054 (45,39) 1
  · change directData.mixedMaps[170]!.pairNumbers[14]! = 3054
    rw [mixed_numbers_code170]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (45,39) 3 2 9 8 170
      masks045 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[170]!.signs[14]! = 1
    rw [mixed_signs_code170]
    decide
  · exact Or.inl rfl

theorem mixed_row_code170_index015 :
    MixedNaturalRow directData (170 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 170 15 3734 (55,49) 1
  · change directData.mixedMaps[170]!.pairNumbers[15]! = 3734
    rw [mixed_numbers_code170]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (55,49) 3 3 9 9 170
      masks055 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[170]!.signs[15]! = 1
    rw [mixed_signs_code170]
    decide
  · exact Or.inl rfl

theorem mixed_row_code170_index016 :
    MixedNaturalRow directData (170 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 170 16 4414 (65,59) 1
  · change directData.mixedMaps[170]!.pairNumbers[16]! = 4414
    rw [mixed_numbers_code170]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (65,59) 2 3 8 9 170
      masks065 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[170]!.signs[16]! = 1
    rw [mixed_signs_code170]
    decide
  · exact Or.inl rfl

theorem mixed_row_code170_index017 :
    MixedNaturalRow directData (170 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 170 17 1675 (25,0) 1
  · change directData.mixedMaps[170]!.pairNumbers[17]! = 1675
    rw [mixed_numbers_code170]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (25,0) 10 10 0 0 170
      masks025 masks000 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[170]!.signs[17]! = 1
    rw [mixed_signs_code170]
    decide
  · exact Or.inl rfl

theorem mixed_row_code170_index018 :
    MixedNaturalRow directData (170 : Fin 256) 18 := by
  apply mixed_natural_row_of_queries directData 170 18 1611 (24,3) (-1)
  · change directData.mixedMaps[170]!.pairNumbers[18]! = 1611
    rw [mixed_numbers_code170]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (24,3) 10 2 0 8 170
      masks024 masks003 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[170]!.signs[18]! = (-1)
    rw [mixed_signs_code170]
    decide
  · exact Or.inr rfl

theorem mixed_row_code170_index019 :
    MixedNaturalRow directData (170 : Fin 256) 19 := by
  apply mixed_natural_row_of_queries directData 170 19 1743 (26,1) (-1)
  · change directData.mixedMaps[170]!.pairNumbers[19]! = 1743
    rw [mixed_numbers_code170]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (26,1) 2 10 8 0 170
      masks026 masks001 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[170]!.signs[19]! = (-1)
    rw [mixed_signs_code170]
    decide
  · exact Or.inr rfl

theorem mixed_row_code170_index020 :
    MixedNaturalRow directData (170 : Fin 256) 20 := by
  apply mixed_natural_row_of_queries directData 170 20 1104 (16,32) (-1)
  · change directData.mixedMaps[170]!.pairNumbers[20]! = 1104
    rw [mixed_numbers_code170]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (16,32) 2 0 8 10 170
      masks016 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[170]!.signs[20]! = (-1)
    rw [mixed_signs_code170]
    decide
  · exact Or.inr rfl

theorem mixed_row_code170_index021 :
    MixedNaturalRow directData (170 : Fin 256) 21 := by
  apply mixed_natural_row_of_queries directData 170 21 1236 (18,30) (-1)
  · change directData.mixedMaps[170]!.pairNumbers[21]! = 1236
    rw [mixed_numbers_code170]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (18,30) 10 8 0 2 170
      masks018 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[170]!.signs[21]! = (-1)
    rw [mixed_signs_code170]
    decide
  · exact Or.inr rfl

theorem mixed_row_code170_index022 :
    MixedNaturalRow directData (170 : Fin 256) 22 := by
  apply mixed_natural_row_of_queries directData 170 22 1172 (17,33) 1
  · change directData.mixedMaps[170]!.pairNumbers[22]! = 1172
    rw [mixed_numbers_code170]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (17,33) 10 0 0 10 170
      masks017 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[170]!.signs[22]! = 1
    rw [mixed_signs_code170]
    decide
  · exact Or.inl rfl

theorem mixed_row_code170_index023 :
    MixedNaturalRow directData (170 : Fin 256) 23 := by
  apply mixed_natural_row_of_queries directData 170 23 1304 (19,31) 1
  · change directData.mixedMaps[170]!.pairNumbers[23]! = 1304
    rw [mixed_numbers_code170]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (19,31) 2 8 8 2 170
      masks019 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[170]!.signs[23]! = 1
    rw [mixed_signs_code170]
    decide
  · exact Or.inl rfl

theorem mixed_row_code170_index024 :
    MixedNaturalRow directData (170 : Fin 256) 24 := by
  apply mixed_natural_row_of_queries directData 170 24 2028 (30,18) (-1)
  · change directData.mixedMaps[170]!.pairNumbers[24]! = 2028
    rw [mixed_numbers_code170]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (30,18) 0 2 10 8 170
      masks030 masks018 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[170]!.signs[24]! = (-1)
    rw [mixed_signs_code170]
    decide
  · exact Or.inr rfl

theorem mixed_row_code170_index025 :
    MixedNaturalRow directData (170 : Fin 256) 25 := by
  apply mixed_natural_row_of_queries directData 170 25 2160 (32,16) (-1)
  · change directData.mixedMaps[170]!.pairNumbers[25]! = 2160
    rw [mixed_numbers_code170]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (32,16) 8 10 2 0 170
      masks032 masks016 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[170]!.signs[25]! = (-1)
    rw [mixed_signs_code170]
    decide
  · exact Or.inr rfl

theorem mixed_row_code170_index026 :
    MixedNaturalRow directData (170 : Fin 256) 26 := by
  apply mixed_natural_row_of_queries directData 170 26 2096 (31,19) 1
  · change directData.mixedMaps[170]!.pairNumbers[26]! = 2096
    rw [mixed_numbers_code170]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (31,19) 8 2 2 8 170
      masks031 masks019 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[170]!.signs[26]! = 1
    rw [mixed_signs_code170]
    decide
  · exact Or.inl rfl

theorem mixed_row_code170_index027 :
    MixedNaturalRow directData (170 : Fin 256) 27 := by
  apply mixed_natural_row_of_queries directData 170 27 2228 (33,17) 1
  · change directData.mixedMaps[170]!.pairNumbers[27]! = 2228
    rw [mixed_numbers_code170]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (33,17) 0 10 10 0 170
      masks033 masks017 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[170]!.signs[27]! = 1
    rw [mixed_signs_code170]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code170 :
    ∀ i : Fin ((mixedCoordinates directData).gram 170).dimension,
      MixedRowSound directData (170 : Fin 256) i := by
  apply mixed_rows_of_natural directData 170 28 mixed_dimension_code170
  intro j
  fin_cases j
  · exact mixed_row_code170_index000
  · exact mixed_row_code170_index001
  · exact mixed_row_code170_index002
  · exact mixed_row_code170_index003
  · exact mixed_row_code170_index004
  · exact mixed_row_code170_index005
  · exact mixed_row_code170_index006
  · exact mixed_row_code170_index007
  · exact mixed_row_code170_index008
  · exact mixed_row_code170_index009
  · exact mixed_row_code170_index010
  · exact mixed_row_code170_index011
  · exact mixed_row_code170_index012
  · exact mixed_row_code170_index013
  · exact mixed_row_code170_index014
  · exact mixed_row_code170_index015
  · exact mixed_row_code170_index016
  · exact mixed_row_code170_index017
  · exact mixed_row_code170_index018
  · exact mixed_row_code170_index019
  · exact mixed_row_code170_index020
  · exact mixed_row_code170_index021
  · exact mixed_row_code170_index022
  · exact mixed_row_code170_index023
  · exact mixed_row_code170_index024
  · exact mixed_row_code170_index025
  · exact mixed_row_code170_index026
  · exact mixed_row_code170_index027

end PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data
