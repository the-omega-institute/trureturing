/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/HoloCode029/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code029 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/HoloCode029/Rows000To008.holo_rows_code029
   digest: Exact holo_rows_code029 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes016Data.Code029Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code029_index000 :
    HoloNaturalRow directData (29 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 29 0 117 (sortPair 1 51) 1
  · change directData.holoMaps[29]!.pairNumbers[0]! = 117
    rw [holo_numbers_code029]
    decide
  · exact row_decode_of_list_query directData 117 (sortPair 1 51) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 51) 8 0 5 1 29
      masks001 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[29]!.signs[0]! = 1
    rw [holo_signs_code029]
    decide
  · exact Or.inl rfl

theorem holo_row_code029_index001 :
    HoloNaturalRow directData (29 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 29 1 306 (sortPair 4 48) 1
  · change directData.holoMaps[29]!.pairNumbers[1]! = 306
    rw [holo_numbers_code029]
    decide
  · exact row_decode_of_list_query directData 306 (sortPair 4 48) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 48) 4 0 9 1 29
      masks004 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[29]!.signs[1]! = 1
    rw [holo_signs_code029]
    decide
  · exact Or.inl rfl

theorem holo_row_code029_index002 :
    HoloNaturalRow directData (29 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 29 2 367 (sortPair 5 47) 1
  · change directData.holoMaps[29]!.pairNumbers[2]! = 367
    rw [holo_numbers_code029]
    decide
  · exact row_decode_of_list_query directData 367 (sortPair 5 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 47) 12 0 1 1 29
      masks005 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[29]!.signs[2]! = 1
    rw [holo_signs_code029]
    decide
  · exact Or.inl rfl

theorem holo_row_code029_index003 :
    HoloNaturalRow directData (29 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 29 3 431 (sortPair 6 50) 1
  · change directData.holoMaps[29]!.pairNumbers[3]! = 431
    rw [holo_numbers_code029]
    decide
  · exact row_decode_of_list_query directData 431 (sortPair 6 50) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 50) 12 8 1 9 29
      masks006 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[29]!.signs[3]! = 1
    rw [holo_signs_code029]
    decide
  · exact Or.inl rfl

theorem holo_row_code029_index004 :
    HoloNaturalRow directData (29 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 29 4 490 (sortPair 7 49) 1
  · change directData.holoMaps[29]!.pairNumbers[4]! = 490
    rw [holo_numbers_code029]
    decide
  · exact row_decode_of_list_query directData 490 (sortPair 7 49) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 49) 4 8 9 9 29
      masks007 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[29]!.signs[4]! = 1
    rw [holo_signs_code029]
    decide
  · exact Or.inl rfl

theorem holo_row_code029_index005 :
    HoloNaturalRow directData (29 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 29 5 611 (sortPair 9 53) 1
  · change directData.holoMaps[29]!.pairNumbers[5]! = 611
    rw [holo_numbers_code029]
    decide
  · exact row_decode_of_list_query directData 611 (sortPair 9 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 9 53) 12 4 1 5 29
      masks009 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[29]!.signs[5]! = 1
    rw [holo_signs_code029]
    decide
  · exact Or.inl rfl

theorem holo_row_code029_index006 :
    HoloNaturalRow directData (29 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 29 6 832 (sortPair 13 52) 1
  · change directData.holoMaps[29]!.pairNumbers[6]! = 832
    rw [holo_numbers_code029]
    decide
  · exact row_decode_of_list_query directData 832 (sortPair 13 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 13 52) 8 4 5 5 29
      masks013 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[29]!.signs[6]! = 1
    rw [holo_signs_code029]
    decide
  · exact Or.inl rfl

theorem holo_row_code029_index007 :
    HoloNaturalRow directData (29 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 29 7 1866 (sortPair 38 61) (-1)
  · change directData.holoMaps[29]!.pairNumbers[7]! = 1866
    rw [holo_numbers_code029]
    decide
  · exact row_decode_of_list_query directData 1866 (sortPair 38 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 38 61) 9 0 4 1 29
      masks038 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[29]!.signs[7]! = (-1)
    rw [holo_signs_code029]
    decide
  · exact Or.inr rfl

theorem holo_row_code029_index008 :
    HoloNaturalRow directData (29 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 29 8 1944 (sortPair 41 58) (-1)
  · change directData.holoMaps[29]!.pairNumbers[8]! = 1944
    rw [holo_numbers_code029]
    decide
  · exact row_decode_of_list_query directData 1944 (sortPair 41 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 41 58) 5 0 8 1 29
      masks041 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[29]!.signs[8]! = (-1)
    rw [holo_signs_code029]
    decide
  · exact Or.inr rfl

theorem holo_rows_code029 :
    ∀ i : Fin ((holoCoordinates directData).gram 29).dimension,
      HoloRowSound directData (29 : Fin 256) i := by
  apply holo_rows_of_natural directData 29 9 holo_dimension_code029
  intro j
  fin_cases j
  · exact holo_row_code029_index000
  · exact holo_row_code029_index001
  · exact holo_row_code029_index002
  · exact holo_row_code029_index003
  · exact holo_row_code029_index004
  · exact holo_row_code029_index005
  · exact holo_row_code029_index006
  · exact holo_row_code029_index007
  · exact holo_row_code029_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data
