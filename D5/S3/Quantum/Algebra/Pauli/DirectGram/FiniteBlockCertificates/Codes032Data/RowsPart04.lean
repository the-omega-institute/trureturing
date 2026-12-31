/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/RowsPart04
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/RowsPart04.holo_row_code038_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes032Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code038_index000 :
    HoloNaturalRow directData (38 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 38 0 27 (sortPair 0 27) 1
  · change directData.holoMaps[38]!.pairNumbers[0]! = 27
    rw [holo_numbers_code038]
    decide
  · exact row_decode_of_list_query directData 27 (sortPair 0 27) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 27) 0 0 6 2 38
      masks000 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[38]!.signs[0]! = 1
    rw [holo_signs_code038]
    decide
  · exact Or.inl rfl

theorem holo_row_code038_index001 :
    HoloNaturalRow directData (38 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 38 1 281 (sortPair 4 23) 1
  · change directData.holoMaps[38]!.pairNumbers[1]! = 281
    rw [holo_numbers_code038]
    decide
  · exact row_decode_of_list_query directData 281 (sortPair 4 23) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 23) 4 0 2 2 38
      masks004 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[38]!.signs[1]! = 1
    rw [holo_signs_code038]
    decide
  · exact Or.inl rfl

theorem holo_row_code038_index002 :
    HoloNaturalRow directData (38 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 38 2 344 (sortPair 5 24) 1
  · change directData.holoMaps[38]!.pairNumbers[2]! = 344
    rw [holo_numbers_code038]
    decide
  · exact row_decode_of_list_query directData 344 (sortPair 5 24) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 24) 12 0 10 2 38
      masks005 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[38]!.signs[2]! = 1
    rw [holo_signs_code038]
    decide
  · exact Or.inl rfl

theorem holo_row_code038_index003 :
    HoloNaturalRow directData (38 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 38 3 406 (sortPair 6 25) 1
  · change directData.holoMaps[38]!.pairNumbers[3]! = 406
    rw [holo_numbers_code038]
    decide
  · exact row_decode_of_list_query directData 406 (sortPair 6 25) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 25) 12 8 10 10 38
      masks006 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[38]!.signs[3]! = 1
    rw [holo_signs_code038]
    decide
  · exact Or.inl rfl

theorem holo_row_code038_index004 :
    HoloNaturalRow directData (38 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 38 4 467 (sortPair 7 26) 1
  · change directData.holoMaps[38]!.pairNumbers[4]! = 467
    rw [holo_numbers_code038]
    decide
  · exact row_decode_of_list_query directData 467 (sortPair 7 26) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 26) 4 8 2 10 38
      masks007 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[38]!.signs[4]! = 1
    rw [holo_signs_code038]
    decide
  · exact Or.inl rfl

theorem holo_row_code038_index005 :
    HoloNaturalRow directData (38 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 38 5 1931 (sortPair 41 45) 1
  · change directData.holoMaps[38]!.pairNumbers[5]! = 1931
    rw [holo_numbers_code038]
    decide
  · exact row_decode_of_list_query directData 1931 (sortPair 41 45) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 41 45) 5 0 3 2 38
      masks041 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[38]!.signs[5]! = 1
    rw [holo_signs_code038]
    decide
  · exact Or.inl rfl

theorem holo_row_code038_index006 :
    HoloNaturalRow directData (38 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 38 6 2146 (sortPair 51 55) 1
  · change directData.holoMaps[38]!.pairNumbers[6]! = 2146
    rw [holo_numbers_code038]
    decide
  · exact row_decode_of_list_query directData 2146 (sortPair 51 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 51 55) 5 1 3 3 38
      masks051 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[38]!.signs[6]! = 1
    rw [holo_signs_code038]
    decide
  · exact Or.inl rfl

theorem holo_row_code038_index007 :
    HoloNaturalRow directData (38 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 38 7 2261 (sortPair 61 65) 1
  · change directData.holoMaps[38]!.pairNumbers[7]! = 2261
    rw [holo_numbers_code038]
    decide
  · exact row_decode_of_list_query directData 2261 (sortPair 61 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 61 65) 4 1 2 3 38
      masks061 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[38]!.signs[7]! = 1
    rw [holo_signs_code038]
    decide
  · exact Or.inl rfl

theorem holo_row_code038_index008 :
    HoloNaturalRow directData (38 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 38 8 529 (sortPair 8 29) 1
  · change directData.holoMaps[38]!.pairNumbers[8]! = 529
    rw [holo_numbers_code038]
    decide
  · exact row_decode_of_list_query directData 529 (sortPair 8 29) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 8 29) 4 4 2 6 38
      masks008 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[38]!.signs[8]! = 1
    rw [holo_signs_code038]
    decide
  · exact Or.inl rfl

theorem holo_row_code038_index009 :
    HoloNaturalRow directData (38 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 38 9 754 (sortPair 12 28) 1
  · change directData.holoMaps[38]!.pairNumbers[9]! = 754
    rw [holo_numbers_code038]
    decide
  · exact row_decode_of_list_query directData 754 (sortPair 12 28) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 12 28) 0 4 6 6 38
      masks012 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[38]!.signs[9]! = 1
    rw [holo_signs_code038]
    decide
  · exact Or.inl rfl

theorem holo_row_code038_index010 :
    HoloNaturalRow directData (38 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 38 10 970 (sortPair 16 34) (-1)
  · change directData.holoMaps[38]!.pairNumbers[10]! = 970
    rw [holo_numbers_code038]
    decide
  · exact row_decode_of_list_query directData 970 (sortPair 16 34) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 16 34) 2 0 4 2 38
      masks016 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[38]!.signs[10]! = (-1)
    rw [holo_signs_code038]
    decide
  · exact Or.inr rfl

theorem holo_row_code038_index011 :
    HoloNaturalRow directData (38 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 38 11 1160 (sortPair 20 30) (-1)
  · change directData.holoMaps[38]!.pairNumbers[11]! = 1160
    rw [holo_numbers_code038]
    decide
  · exact row_decode_of_list_query directData 1160 (sortPair 20 30) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 20 30) 6 0 0 2 38
      masks020 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[38]!.signs[11]! = (-1)
    rw [holo_signs_code038]
    decide
  · exact Or.inr rfl

theorem holo_row_code038_index012 :
    HoloNaturalRow directData (38 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 38 12 1212 (sortPair 21 36) (-1)
  · change directData.holoMaps[38]!.pairNumbers[12]! = 1212
    rw [holo_numbers_code038]
    decide
  · exact row_decode_of_list_query directData 1212 (sortPair 21 36) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 21 36) 6 4 0 6 38
      masks021 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[38]!.signs[12]! = (-1)
    rw [holo_signs_code038]
    decide
  · exact Or.inr rfl

theorem holo_row_code038_index013 :
    HoloNaturalRow directData (38 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 38 13 1256 (sortPair 22 35) (-1)
  · change directData.holoMaps[38]!.pairNumbers[13]! = 1256
    rw [holo_numbers_code038]
    decide
  · exact row_decode_of_list_query directData 1256 (sortPair 22 35) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 22 35) 2 4 4 6 38
      masks022 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[38]!.signs[13]! = (-1)
    rw [holo_signs_code038]
    decide
  · exact Or.inr rfl

theorem holo_rows_code038 :
    ∀ i : Fin ((holoCoordinates directData).gram 38).dimension,
      HoloRowSound directData (38 : Fin 256) i := by
  apply holo_rows_of_natural directData 38 14 holo_dimension_code038
  intro j
  fin_cases j
  · exact holo_row_code038_index000
  · exact holo_row_code038_index001
  · exact holo_row_code038_index002
  · exact holo_row_code038_index003
  · exact holo_row_code038_index004
  · exact holo_row_code038_index005
  · exact holo_row_code038_index006
  · exact holo_row_code038_index007
  · exact holo_row_code038_index008
  · exact holo_row_code038_index009
  · exact holo_row_code038_index010
  · exact holo_row_code038_index011
  · exact holo_row_code038_index012
  · exact holo_row_code038_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code038_index000 :
    MixedNaturalRow directData (38 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 38 0 27 (0,27) 1
  · change directData.mixedMaps[38]!.pairNumbers[0]! = 27
    rw [mixed_numbers_code038]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (0,27) 0 0 6 2 38
      masks000 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[38]!.signs[0]! = 1
    rw [mixed_signs_code038]
    decide
  · exact Or.inl rfl

theorem mixed_row_code038_index001 :
    MixedNaturalRow directData (38 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 38 1 291 (4,23) 1
  · change directData.mixedMaps[38]!.pairNumbers[1]! = 291
    rw [mixed_numbers_code038]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (4,23) 4 0 2 2 38
      masks004 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[38]!.signs[1]! = 1
    rw [mixed_signs_code038]
    decide
  · exact Or.inl rfl

theorem mixed_row_code038_index002 :
    MixedNaturalRow directData (38 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 38 2 359 (5,24) 1
  · change directData.mixedMaps[38]!.pairNumbers[2]! = 359
    rw [mixed_numbers_code038]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (5,24) 12 0 10 2 38
      masks005 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[38]!.signs[2]! = 1
    rw [mixed_signs_code038]
    decide
  · exact Or.inl rfl

theorem mixed_row_code038_index003 :
    MixedNaturalRow directData (38 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 38 3 427 (6,25) 1
  · change directData.mixedMaps[38]!.pairNumbers[3]! = 427
    rw [mixed_numbers_code038]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (6,25) 12 8 10 10 38
      masks006 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[38]!.signs[3]! = 1
    rw [mixed_signs_code038]
    decide
  · exact Or.inl rfl

theorem mixed_row_code038_index004 :
    MixedNaturalRow directData (38 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 38 4 495 (7,26) 1
  · change directData.mixedMaps[38]!.pairNumbers[4]! = 495
    rw [mixed_numbers_code038]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (7,26) 4 8 2 10 38
      masks007 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[38]!.signs[4]! = 1
    rw [mixed_signs_code038]
    decide
  · exact Or.inl rfl

theorem mixed_row_code038_index005 :
    MixedNaturalRow directData (38 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 38 5 2792 (41,45) 1
  · change directData.mixedMaps[38]!.pairNumbers[5]! = 2792
    rw [mixed_numbers_code038]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (41,45) 5 0 3 2 38
      masks041 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[38]!.signs[5]! = 1
    rw [mixed_signs_code038]
    decide
  · exact Or.inl rfl

theorem mixed_row_code038_index006 :
    MixedNaturalRow directData (38 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 38 6 3472 (51,55) 1
  · change directData.mixedMaps[38]!.pairNumbers[6]! = 3472
    rw [mixed_numbers_code038]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (51,55) 5 1 3 3 38
      masks051 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[38]!.signs[6]! = 1
    rw [mixed_signs_code038]
    decide
  · exact Or.inl rfl

theorem mixed_row_code038_index007 :
    MixedNaturalRow directData (38 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 38 7 4152 (61,65) 1
  · change directData.mixedMaps[38]!.pairNumbers[7]! = 4152
    rw [mixed_numbers_code038]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (61,65) 4 1 2 3 38
      masks061 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[38]!.signs[7]! = 1
    rw [mixed_signs_code038]
    decide
  · exact Or.inl rfl

theorem mixed_row_code038_index008 :
    MixedNaturalRow directData (38 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 38 8 565 (8,29) 1
  · change directData.mixedMaps[38]!.pairNumbers[8]! = 565
    rw [mixed_numbers_code038]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (8,29) 4 4 2 6 38
      masks008 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[38]!.signs[8]! = 1
    rw [mixed_signs_code038]
    decide
  · exact Or.inl rfl

theorem mixed_row_code038_index009 :
    MixedNaturalRow directData (38 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 38 9 832 (12,28) 1
  · change directData.mixedMaps[38]!.pairNumbers[9]! = 832
    rw [mixed_numbers_code038]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (12,28) 0 4 6 6 38
      masks012 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[38]!.signs[9]! = 1
    rw [mixed_signs_code038]
    decide
  · exact Or.inl rfl

theorem mixed_row_code038_index010 :
    MixedNaturalRow directData (38 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 38 10 1545 (23,4) 1
  · change directData.mixedMaps[38]!.pairNumbers[10]! = 1545
    rw [mixed_numbers_code038]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (23,4) 2 2 4 0 38
      masks023 masks004 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[38]!.signs[10]! = 1
    rw [mixed_signs_code038]
    decide
  · exact Or.inl rfl

theorem mixed_row_code038_index011 :
    MixedNaturalRow directData (38 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 38 11 1613 (24,5) 1
  · change directData.mixedMaps[38]!.pairNumbers[11]! = 1613
    rw [mixed_numbers_code038]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (24,5) 10 2 12 0 38
      masks024 masks005 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[38]!.signs[11]! = 1
    rw [mixed_signs_code038]
    decide
  · exact Or.inl rfl

theorem mixed_row_code038_index012 :
    MixedNaturalRow directData (38 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 38 12 1681 (25,6) 1
  · change directData.mixedMaps[38]!.pairNumbers[12]! = 1681
    rw [mixed_numbers_code038]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (25,6) 10 10 12 8 38
      masks025 masks006 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[38]!.signs[12]! = 1
    rw [mixed_signs_code038]
    decide
  · exact Or.inl rfl

theorem mixed_row_code038_index013 :
    MixedNaturalRow directData (38 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 38 13 1749 (26,7) 1
  · change directData.mixedMaps[38]!.pairNumbers[13]! = 1749
    rw [mixed_numbers_code038]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (26,7) 2 10 4 8 38
      masks026 masks007 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[38]!.signs[13]! = 1
    rw [mixed_signs_code038]
    decide
  · exact Or.inl rfl

theorem mixed_row_code038_index014 :
    MixedNaturalRow directData (38 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 38 14 3056 (45,41) 1
  · change directData.mixedMaps[38]!.pairNumbers[14]! = 3056
    rw [mixed_numbers_code038]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (45,41) 3 2 5 0 38
      masks045 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[38]!.signs[14]! = 1
    rw [mixed_signs_code038]
    decide
  · exact Or.inl rfl

theorem mixed_row_code038_index015 :
    MixedNaturalRow directData (38 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 38 15 3736 (55,51) 1
  · change directData.mixedMaps[38]!.pairNumbers[15]! = 3736
    rw [mixed_numbers_code038]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (55,51) 3 3 5 1 38
      masks055 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[38]!.signs[15]! = 1
    rw [mixed_signs_code038]
    decide
  · exact Or.inl rfl

theorem mixed_row_code038_index016 :
    MixedNaturalRow directData (38 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 38 16 4416 (65,61) 1
  · change directData.mixedMaps[38]!.pairNumbers[16]! = 4416
    rw [mixed_numbers_code038]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (65,61) 2 3 4 1 38
      masks065 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[38]!.signs[16]! = 1
    rw [mixed_signs_code038]
    decide
  · exact Or.inl rfl

theorem mixed_row_code038_index017 :
    MixedNaturalRow directData (38 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 38 17 1809 (27,0) 1
  · change directData.mixedMaps[38]!.pairNumbers[17]! = 1809
    rw [mixed_numbers_code038]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (27,0) 6 2 0 0 38
      masks027 masks000 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[38]!.signs[17]! = 1
    rw [mixed_signs_code038]
    decide
  · exact Or.inl rfl

theorem mixed_row_code038_index018 :
    MixedNaturalRow directData (38 : Fin 256) 18 := by
  apply mixed_natural_row_of_queries directData 38 18 1888 (28,12) 1
  · change directData.mixedMaps[38]!.pairNumbers[18]! = 1888
    rw [mixed_numbers_code038]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (28,12) 6 6 0 4 38
      masks028 masks012 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[38]!.signs[18]! = 1
    rw [mixed_signs_code038]
    decide
  · exact Or.inl rfl

theorem mixed_row_code038_index019 :
    MixedNaturalRow directData (38 : Fin 256) 19 := by
  apply mixed_natural_row_of_queries directData 38 19 1951 (29,8) 1
  · change directData.mixedMaps[38]!.pairNumbers[19]! = 1951
    rw [mixed_numbers_code038]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (29,8) 2 6 4 4 38
      masks029 masks008 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[38]!.signs[19]! = 1
    rw [mixed_signs_code038]
    decide
  · exact Or.inl rfl

theorem mixed_row_code038_index020 :
    MixedNaturalRow directData (38 : Fin 256) 20 := by
  apply mixed_natural_row_of_queries directData 38 20 1106 (16,34) (-1)
  · change directData.mixedMaps[38]!.pairNumbers[20]! = 1106
    rw [mixed_numbers_code038]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (16,34) 2 0 4 2 38
      masks016 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[38]!.signs[20]! = (-1)
    rw [mixed_signs_code038]
    decide
  · exact Or.inr rfl

theorem mixed_row_code038_index021 :
    MixedNaturalRow directData (38 : Fin 256) 21 := by
  apply mixed_natural_row_of_queries directData 38 21 1370 (20,30) (-1)
  · change directData.mixedMaps[38]!.pairNumbers[21]! = 1370
    rw [mixed_numbers_code038]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (20,30) 6 0 0 2 38
      masks020 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[38]!.signs[21]! = (-1)
    rw [mixed_signs_code038]
    decide
  · exact Or.inr rfl

theorem mixed_row_code038_index022 :
    MixedNaturalRow directData (38 : Fin 256) 22 := by
  apply mixed_natural_row_of_queries directData 38 22 1443 (21,36) (-1)
  · change directData.mixedMaps[38]!.pairNumbers[22]! = 1443
    rw [mixed_numbers_code038]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (21,36) 6 4 0 6 38
      masks021 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[38]!.signs[22]! = (-1)
    rw [mixed_signs_code038]
    decide
  · exact Or.inr rfl

theorem mixed_row_code038_index023 :
    MixedNaturalRow directData (38 : Fin 256) 23 := by
  apply mixed_natural_row_of_queries directData 38 23 1509 (22,35) (-1)
  · change directData.mixedMaps[38]!.pairNumbers[23]! = 1509
    rw [mixed_numbers_code038]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (22,35) 2 4 4 6 38
      masks022 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[38]!.signs[23]! = (-1)
    rw [mixed_signs_code038]
    decide
  · exact Or.inr rfl

theorem mixed_row_code038_index024 :
    MixedNaturalRow directData (38 : Fin 256) 24 := by
  apply mixed_natural_row_of_queries directData 38 24 2030 (30,20) (-1)
  · change directData.mixedMaps[38]!.pairNumbers[24]! = 2030
    rw [mixed_numbers_code038]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (30,20) 0 2 6 0 38
      masks030 masks020 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[38]!.signs[24]! = (-1)
    rw [mixed_signs_code038]
    decide
  · exact Or.inr rfl

theorem mixed_row_code038_index025 :
    MixedNaturalRow directData (38 : Fin 256) 25 := by
  apply mixed_natural_row_of_queries directData 38 25 2294 (34,16) (-1)
  · change directData.mixedMaps[38]!.pairNumbers[25]! = 2294
    rw [mixed_numbers_code038]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (34,16) 4 2 2 0 38
      masks034 masks016 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[38]!.signs[25]! = (-1)
    rw [mixed_signs_code038]
    decide
  · exact Or.inr rfl

theorem mixed_row_code038_index026 :
    MixedNaturalRow directData (38 : Fin 256) 26 := by
  apply mixed_natural_row_of_queries directData 38 26 2367 (35,22) (-1)
  · change directData.mixedMaps[38]!.pairNumbers[26]! = 2367
    rw [mixed_numbers_code038]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (35,22) 4 6 2 4 38
      masks035 masks022 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[38]!.signs[26]! = (-1)
    rw [mixed_signs_code038]
    decide
  · exact Or.inr rfl

theorem mixed_row_code038_index027 :
    MixedNaturalRow directData (38 : Fin 256) 27 := by
  apply mixed_natural_row_of_queries directData 38 27 2433 (36,21) (-1)
  · change directData.mixedMaps[38]!.pairNumbers[27]! = 2433
    rw [mixed_numbers_code038]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (36,21) 0 6 6 4 38
      masks036 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[38]!.signs[27]! = (-1)
    rw [mixed_signs_code038]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code038 :
    ∀ i : Fin ((mixedCoordinates directData).gram 38).dimension,
      MixedRowSound directData (38 : Fin 256) i := by
  apply mixed_rows_of_natural directData 38 28 mixed_dimension_code038
  intro j
  fin_cases j
  · exact mixed_row_code038_index000
  · exact mixed_row_code038_index001
  · exact mixed_row_code038_index002
  · exact mixed_row_code038_index003
  · exact mixed_row_code038_index004
  · exact mixed_row_code038_index005
  · exact mixed_row_code038_index006
  · exact mixed_row_code038_index007
  · exact mixed_row_code038_index008
  · exact mixed_row_code038_index009
  · exact mixed_row_code038_index010
  · exact mixed_row_code038_index011
  · exact mixed_row_code038_index012
  · exact mixed_row_code038_index013
  · exact mixed_row_code038_index014
  · exact mixed_row_code038_index015
  · exact mixed_row_code038_index016
  · exact mixed_row_code038_index017
  · exact mixed_row_code038_index018
  · exact mixed_row_code038_index019
  · exact mixed_row_code038_index020
  · exact mixed_row_code038_index021
  · exact mixed_row_code038_index022
  · exact mixed_row_code038_index023
  · exact mixed_row_code038_index024
  · exact mixed_row_code038_index025
  · exact mixed_row_code038_index026
  · exact mixed_row_code038_index027

end PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data
