/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/HoloCode038/Rows000To013
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code038 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/HoloCode038/Rows000To013.holo_rows_code038
   digest: Exact holo_rows_code038 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes032Data.Code038Facts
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
