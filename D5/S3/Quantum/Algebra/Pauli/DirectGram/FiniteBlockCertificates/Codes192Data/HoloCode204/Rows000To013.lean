/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/HoloCode204/Rows000To013
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code204 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/HoloCode204/Rows000To013.holo_rows_code204
   digest: Exact holo_rows_code204 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes192Data.Code204Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code204_index000 :
    HoloNaturalRow directData (204 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 204 0 10 (sortPair 0 10) 1
  · change directData.holoMaps[204]!.pairNumbers[0]! = 10
    rw [holo_numbers_code204]
    decide
  · exact row_decode_of_list_query directData 10 (sortPair 0 10) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 10) 0 0 12 12 204
      masks000 masks010 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[204]!.signs[0]! = 1
    rw [holo_signs_code204]
    decide
  · exact Or.inl rfl

theorem holo_row_code204_index001 :
    HoloNaturalRow directData (204 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 204 1 139 (sortPair 2 8) 1
  · change directData.holoMaps[204]!.pairNumbers[1]! = 139
    rw [holo_numbers_code204]
    decide
  · exact row_decode_of_list_query directData 139 (sortPair 2 8) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 8) 8 8 4 4 204
      masks002 masks008 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[204]!.signs[1]! = 1
    rw [holo_signs_code204]
    decide
  · exact Or.inl rfl

theorem holo_row_code204_index002 :
    HoloNaturalRow directData (204 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 204 2 1056 (sortPair 18 21) 1
  · change directData.holoMaps[204]!.pairNumbers[2]! = 1056
    rw [holo_numbers_code204]
    decide
  · exact row_decode_of_list_query directData 1056 (sortPair 18 21) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 18 21) 10 8 6 4 204
      masks018 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[204]!.signs[2]! = 1
    rw [holo_signs_code204]
    decide
  · exact Or.inl rfl

theorem holo_row_code204_index003 :
    HoloNaturalRow directData (204 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 204 3 1378 (sortPair 25 28) 1
  · change directData.holoMaps[204]!.pairNumbers[3]! = 1378
    rw [holo_numbers_code204]
    decide
  · exact row_decode_of_list_query directData 1378 (sortPair 25 28) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 25 28) 10 10 6 6 204
      masks025 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[204]!.signs[3]! = 1
    rw [holo_signs_code204]
    decide
  · exact Or.inl rfl

theorem holo_row_code204_index004 :
    HoloNaturalRow directData (204 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 204 4 1651 (sortPair 32 35) 1
  · change directData.holoMaps[204]!.pairNumbers[4]! = 1651
    rw [holo_numbers_code204]
    decide
  · exact row_decode_of_list_query directData 1651 (sortPair 32 35) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 32 35) 8 10 4 6 204
      masks032 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[204]!.signs[4]! = 1
    rw [holo_signs_code204]
    decide
  · exact Or.inl rfl

theorem holo_row_code204_index005 :
    HoloNaturalRow directData (204 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 204 5 1875 (sortPair 39 42) 1
  · change directData.holoMaps[204]!.pairNumbers[5]! = 1875
    rw [holo_numbers_code204]
    decide
  · exact row_decode_of_list_query directData 1875 (sortPair 39 42) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 39 42) 9 8 5 4 204
      masks039 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[204]!.signs[5]! = 1
    rw [holo_signs_code204]
    decide
  · exact Or.inl rfl

theorem holo_row_code204_index006 :
    HoloNaturalRow directData (204 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 204 6 2110 (sortPair 49 52) 1
  · change directData.holoMaps[204]!.pairNumbers[6]! = 2110
    rw [holo_numbers_code204]
    decide
  · exact row_decode_of_list_query directData 2110 (sortPair 49 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 49 52) 9 9 5 5 204
      masks049 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[204]!.signs[6]! = 1
    rw [holo_signs_code204]
    decide
  · exact Or.inl rfl

theorem holo_row_code204_index007 :
    HoloNaturalRow directData (204 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 204 7 2245 (sortPair 59 62) 1
  · change directData.holoMaps[204]!.pairNumbers[7]! = 2245
    rw [holo_numbers_code204]
    decide
  · exact row_decode_of_list_query directData 2245 (sortPair 59 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 59 62) 8 9 4 5 204
      masks059 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[204]!.signs[7]! = 1
    rw [holo_signs_code204]
    decide
  · exact Or.inl rfl

theorem holo_row_code204_index008 :
    HoloNaturalRow directData (204 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 204 8 77 (sortPair 1 11) (-1)
  · change directData.holoMaps[204]!.pairNumbers[8]! = 77
    rw [holo_numbers_code204]
    decide
  · exact row_decode_of_list_query directData 77 (sortPair 1 11) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 11) 8 0 4 12 204
      masks001 masks011 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[204]!.signs[8]! = (-1)
    rw [holo_signs_code204]
    decide
  · exact Or.inr rfl

theorem holo_row_code204_index009 :
    HoloNaturalRow directData (204 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 204 9 204 (sortPair 3 9) (-1)
  · change directData.holoMaps[204]!.pairNumbers[9]! = 204
    rw [holo_numbers_code204]
    decide
  · exact row_decode_of_list_query directData 204 (sortPair 3 9) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 9) 0 8 12 4 204
      masks003 masks009 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[204]!.signs[9]! = (-1)
    rw [holo_signs_code204]
    decide
  · exact Or.inr rfl

theorem holo_row_code204_index010 :
    HoloNaturalRow directData (204 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 204 10 272 (sortPair 4 14) (-1)
  · change directData.holoMaps[204]!.pairNumbers[10]! = 272
    rw [holo_numbers_code204]
    decide
  · exact row_decode_of_list_query directData 272 (sortPair 4 14) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 14) 4 0 8 12 204
      masks004 masks014 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[204]!.signs[10]! = (-1)
    rw [holo_signs_code204]
    decide
  · exact Or.inr rfl

theorem holo_row_code204_index011 :
    HoloNaturalRow directData (204 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 204 11 393 (sortPair 6 12) (-1)
  · change directData.holoMaps[204]!.pairNumbers[11]! = 393
    rw [holo_numbers_code204]
    decide
  · exact row_decode_of_list_query directData 393 (sortPair 6 12) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 12) 12 8 0 4 204
      masks006 masks012 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[204]!.signs[11]! = (-1)
    rw [holo_signs_code204]
    decide
  · exact Or.inr rfl

theorem holo_row_code204_index012 :
    HoloNaturalRow directData (204 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 204 12 335 (sortPair 5 15) 1
  · change directData.holoMaps[204]!.pairNumbers[12]! = 335
    rw [holo_numbers_code204]
    decide
  · exact row_decode_of_list_query directData 335 (sortPair 5 15) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 15) 12 0 0 12 204
      masks005 masks015 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[204]!.signs[12]! = 1
    rw [holo_signs_code204]
    decide
  · exact Or.inl rfl

theorem holo_row_code204_index013 :
    HoloNaturalRow directData (204 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 204 13 454 (sortPair 7 13) 1
  · change directData.holoMaps[204]!.pairNumbers[13]! = 454
    rw [holo_numbers_code204]
    decide
  · exact row_decode_of_list_query directData 454 (sortPair 7 13) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 13) 4 8 8 4 204
      masks007 masks013 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[204]!.signs[13]! = 1
    rw [holo_signs_code204]
    decide
  · exact Or.inl rfl

theorem holo_rows_code204 :
    ∀ i : Fin ((holoCoordinates directData).gram 204).dimension,
      HoloRowSound directData (204 : Fin 256) i := by
  apply holo_rows_of_natural directData 204 14 holo_dimension_code204
  intro j
  fin_cases j
  · exact holo_row_code204_index000
  · exact holo_row_code204_index001
  · exact holo_row_code204_index002
  · exact holo_row_code204_index003
  · exact holo_row_code204_index004
  · exact holo_row_code204_index005
  · exact holo_row_code204_index006
  · exact holo_row_code204_index007
  · exact holo_row_code204_index008
  · exact holo_row_code204_index009
  · exact holo_row_code204_index010
  · exact holo_row_code204_index011
  · exact holo_row_code204_index012
  · exact holo_row_code204_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data
