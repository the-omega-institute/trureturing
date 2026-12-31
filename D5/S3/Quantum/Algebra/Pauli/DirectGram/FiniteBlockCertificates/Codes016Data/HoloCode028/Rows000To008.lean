/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/HoloCode028/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code028 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/HoloCode028/Rows000To008.holo_rows_code028
   digest: Exact holo_rows_code028 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes016Data.Code028Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code028_index000 :
    HoloNaturalRow directData (28 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 28 0 127 (sortPair 1 61) 1
  · change directData.holoMaps[28]!.pairNumbers[0]! = 127
    rw [holo_numbers_code028]
    decide
  · exact row_decode_of_list_query directData 127 (sortPair 1 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 61) 8 0 4 1 28
      masks001 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[28]!.signs[0]! = 1
    rw [holo_signs_code028]
    decide
  · exact Or.inl rfl

theorem holo_row_code028_index001 :
    HoloNaturalRow directData (28 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 28 1 316 (sortPair 4 58) 1
  · change directData.holoMaps[28]!.pairNumbers[1]! = 316
    rw [holo_numbers_code028]
    decide
  · exact row_decode_of_list_query directData 316 (sortPair 4 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 58) 4 0 8 1 28
      masks004 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[28]!.signs[1]! = 1
    rw [holo_signs_code028]
    decide
  · exact Or.inl rfl

theorem holo_row_code028_index002 :
    HoloNaturalRow directData (28 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 28 2 377 (sortPair 5 57) 1
  · change directData.holoMaps[28]!.pairNumbers[2]! = 377
    rw [holo_numbers_code028]
    decide
  · exact row_decode_of_list_query directData 377 (sortPair 5 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 57) 12 0 0 1 28
      masks005 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[28]!.signs[2]! = 1
    rw [holo_signs_code028]
    decide
  · exact Or.inl rfl

theorem holo_row_code028_index003 :
    HoloNaturalRow directData (28 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 28 3 441 (sortPair 6 60) 1
  · change directData.holoMaps[28]!.pairNumbers[3]! = 441
    rw [holo_numbers_code028]
    decide
  · exact row_decode_of_list_query directData 441 (sortPair 6 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 60) 12 8 0 9 28
      masks006 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[28]!.signs[3]! = 1
    rw [holo_signs_code028]
    decide
  · exact Or.inl rfl

theorem holo_row_code028_index004 :
    HoloNaturalRow directData (28 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 28 4 500 (sortPair 7 59) 1
  · change directData.holoMaps[28]!.pairNumbers[4]! = 500
    rw [holo_numbers_code028]
    decide
  · exact row_decode_of_list_query directData 500 (sortPair 7 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 59) 4 8 8 9 28
      masks007 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[28]!.signs[4]! = 1
    rw [holo_signs_code028]
    decide
  · exact Or.inl rfl

theorem holo_row_code028_index005 :
    HoloNaturalRow directData (28 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 28 5 621 (sortPair 9 63) 1
  · change directData.holoMaps[28]!.pairNumbers[5]! = 621
    rw [holo_numbers_code028]
    decide
  · exact row_decode_of_list_query directData 621 (sortPair 9 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 9 63) 12 4 0 5 28
      masks009 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[28]!.signs[5]! = 1
    rw [holo_signs_code028]
    decide
  · exact Or.inl rfl

theorem holo_row_code028_index006 :
    HoloNaturalRow directData (28 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 28 6 842 (sortPair 13 62) 1
  · change directData.holoMaps[28]!.pairNumbers[6]! = 842
    rw [holo_numbers_code028]
    decide
  · exact row_decode_of_list_query directData 842 (sortPair 13 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 13 62) 8 4 4 5 28
      masks013 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[28]!.signs[6]! = 1
    rw [holo_signs_code028]
    decide
  · exact Or.inl rfl

theorem holo_row_code028_index007 :
    HoloNaturalRow directData (28 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 28 7 1934 (sortPair 41 48) (-1)
  · change directData.holoMaps[28]!.pairNumbers[7]! = 1934
    rw [holo_numbers_code028]
    decide
  · exact row_decode_of_list_query directData 1934 (sortPair 41 48) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 41 48) 5 0 9 1 28
      masks041 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[28]!.signs[7]! = (-1)
    rw [holo_signs_code028]
    decide
  · exact Or.inr rfl

theorem holo_row_code028_index008 :
    HoloNaturalRow directData (28 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 28 8 1856 (sortPair 38 51) (-1)
  · change directData.holoMaps[28]!.pairNumbers[8]! = 1856
    rw [holo_numbers_code028]
    decide
  · exact row_decode_of_list_query directData 1856 (sortPair 38 51) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 38 51) 9 0 5 1 28
      masks038 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[28]!.signs[8]! = (-1)
    rw [holo_signs_code028]
    decide
  · exact Or.inr rfl

theorem holo_rows_code028 :
    ∀ i : Fin ((holoCoordinates directData).gram 28).dimension,
      HoloRowSound directData (28 : Fin 256) i := by
  apply holo_rows_of_natural directData 28 9 holo_dimension_code028
  intro j
  fin_cases j
  · exact holo_row_code028_index000
  · exact holo_row_code028_index001
  · exact holo_row_code028_index002
  · exact holo_row_code028_index003
  · exact holo_row_code028_index004
  · exact holo_row_code028_index005
  · exact holo_row_code028_index006
  · exact holo_row_code028_index007
  · exact holo_row_code028_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data
