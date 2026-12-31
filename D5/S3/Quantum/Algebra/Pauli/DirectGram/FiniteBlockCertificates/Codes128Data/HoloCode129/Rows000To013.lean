/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/HoloCode129/Rows000To013
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code129 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/HoloCode129/Rows000To013.holo_rows_code129
   digest: Exact holo_rows_code129 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes128Data.Code129Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code129_index000 :
    HoloNaturalRow directData (129 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 129 0 40 (sortPair 0 40) 1
  · change directData.holoMaps[129]!.pairNumbers[0]! = 40
    rw [holo_numbers_code129]
    decide
  · exact row_decode_of_list_query directData 40 (sortPair 0 40) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 40) 0 0 1 8 129
      masks000 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[129]!.signs[0]! = 1
    rw [holo_signs_code129]
    decide
  · exact Or.inl rfl

theorem holo_row_code129_index001 :
    HoloNaturalRow directData (129 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 129 1 232 (sortPair 3 37) 1
  · change directData.holoMaps[129]!.pairNumbers[1]! = 232
    rw [holo_numbers_code129]
    decide
  · exact row_decode_of_list_query directData 232 (sortPair 3 37) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 37) 0 8 1 0 129
      masks003 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[129]!.signs[1]! = 1
    rw [holo_signs_code129]
    decide
  · exact Or.inl rfl

theorem holo_row_code129_index002 :
    HoloNaturalRow directData (129 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 129 2 482 (sortPair 7 41) 1
  · change directData.holoMaps[129]!.pairNumbers[2]! = 482
    rw [holo_numbers_code129]
    decide
  · exact row_decode_of_list_query directData 482 (sortPair 7 41) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 41) 4 8 5 0 129
      masks007 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[129]!.signs[2]! = 1
    rw [holo_signs_code129]
    decide
  · exact Or.inl rfl

theorem holo_row_code129_index003 :
    HoloNaturalRow directData (129 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 129 3 713 (sortPair 11 42) 1
  · change directData.holoMaps[129]!.pairNumbers[3]! = 713
    rw [holo_numbers_code129]
    decide
  · exact row_decode_of_list_query directData 713 (sortPair 11 42) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 42) 4 12 5 4 129
      masks011 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[129]!.signs[3]! = 1
    rw [holo_signs_code129]
    decide
  · exact Or.inl rfl

theorem holo_row_code129_index004 :
    HoloNaturalRow directData (129 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 129 4 928 (sortPair 15 43) 1
  · change directData.holoMaps[129]!.pairNumbers[4]! = 928
    rw [holo_numbers_code129]
    decide
  · exact row_decode_of_list_query directData 928 (sortPair 15 43) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 43) 0 12 1 4 129
      masks015 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[129]!.signs[4]! = 1
    rw [holo_signs_code129]
    decide
  · exact Or.inl rfl

theorem holo_row_code129_index005 :
    HoloNaturalRow directData (129 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 129 5 1127 (sortPair 19 44) 1
  · change directData.holoMaps[129]!.pairNumbers[5]! = 1127
    rw [holo_numbers_code129]
    decide
  · exact row_decode_of_list_query directData 1127 (sortPair 19 44) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 19 44) 2 8 3 0 129
      masks019 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[129]!.signs[5]! = 1
    rw [holo_signs_code129]
    decide
  · exact Or.inl rfl

theorem holo_row_code129_index006 :
    HoloNaturalRow directData (129 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 129 6 1436 (sortPair 26 45) 1
  · change directData.holoMaps[129]!.pairNumbers[6]! = 1436
    rw [holo_numbers_code129]
    decide
  · exact row_decode_of_list_query directData 1436 (sortPair 26 45) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 26 45) 2 10 3 2 129
      masks026 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[129]!.signs[6]! = 1
    rw [holo_signs_code129]
    decide
  · exact Or.inl rfl

theorem holo_row_code129_index007 :
    HoloNaturalRow directData (129 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 129 7 1696 (sortPair 33 46) 1
  · change directData.holoMaps[129]!.pairNumbers[7]! = 1696
    rw [holo_numbers_code129]
    decide
  · exact row_decode_of_list_query directData 1696 (sortPair 33 46) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 33 46) 0 10 1 2 129
      masks033 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[129]!.signs[7]! = 1
    rw [holo_signs_code129]
    decide
  · exact Or.inl rfl

theorem holo_row_code129_index008 :
    HoloNaturalRow directData (129 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 129 8 169 (sortPair 2 38) (-1)
  · change directData.holoMaps[129]!.pairNumbers[8]! = 169
    rw [holo_numbers_code129]
    decide
  · exact row_decode_of_list_query directData 169 (sortPair 2 38) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 38) 8 8 9 0 129
      masks002 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[129]!.signs[8]! = (-1)
    rw [holo_signs_code129]
    decide
  · exact Or.inr rfl

theorem holo_row_code129_index009 :
    HoloNaturalRow directData (129 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 129 9 105 (sortPair 1 39) (-1)
  · change directData.holoMaps[129]!.pairNumbers[9]! = 105
    rw [holo_numbers_code129]
    decide
  · exact row_decode_of_list_query directData 105 (sortPair 1 39) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 39) 8 0 9 8 129
      masks001 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[129]!.signs[9]! = (-1)
    rw [holo_signs_code129]
    decide
  · exact Or.inr rfl

theorem holo_row_code129_index010 :
    HoloNaturalRow directData (129 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 129 10 2081 (sortPair 47 60) 1
  · change directData.holoMaps[129]!.pairNumbers[10]! = 2081
    rw [holo_numbers_code129]
    decide
  · exact row_decode_of_list_query directData 2081 (sortPair 47 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 47 60) 1 1 0 9 129
      masks047 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[129]!.signs[10]! = 1
    rw [holo_signs_code129]
    decide
  · exact Or.inl rfl

theorem holo_row_code129_index011 :
    HoloNaturalRow directData (129 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 129 11 2132 (sortPair 50 57) 1
  · change directData.holoMaps[129]!.pairNumbers[11]! = 2132
    rw [holo_numbers_code129]
    decide
  · exact row_decode_of_list_query directData 2132 (sortPair 50 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 50 57) 1 9 0 1 129
      masks050 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[129]!.signs[11]! = 1
    rw [holo_signs_code129]
    decide
  · exact Or.inl rfl

theorem holo_row_code129_index012 :
    HoloNaturalRow directData (129 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 129 12 2116 (sortPair 49 58) (-1)
  · change directData.holoMaps[129]!.pairNumbers[12]! = 2116
    rw [holo_numbers_code129]
    decide
  · exact row_decode_of_list_query directData 2116 (sortPair 49 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 49 58) 9 9 8 1 129
      masks049 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[129]!.signs[12]! = (-1)
    rw [holo_signs_code129]
    decide
  · exact Or.inr rfl

theorem holo_row_code129_index013 :
    HoloNaturalRow directData (129 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 129 13 2099 (sortPair 48 59) (-1)
  · change directData.holoMaps[129]!.pairNumbers[13]! = 2099
    rw [holo_numbers_code129]
    decide
  · exact row_decode_of_list_query directData 2099 (sortPair 48 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 48 59) 9 1 8 9 129
      masks048 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[129]!.signs[13]! = (-1)
    rw [holo_signs_code129]
    decide
  · exact Or.inr rfl

theorem holo_rows_code129 :
    ∀ i : Fin ((holoCoordinates directData).gram 129).dimension,
      HoloRowSound directData (129 : Fin 256) i := by
  apply holo_rows_of_natural directData 129 14 holo_dimension_code129
  intro j
  fin_cases j
  · exact holo_row_code129_index000
  · exact holo_row_code129_index001
  · exact holo_row_code129_index002
  · exact holo_row_code129_index003
  · exact holo_row_code129_index004
  · exact holo_row_code129_index005
  · exact holo_row_code129_index006
  · exact holo_row_code129_index007
  · exact holo_row_code129_index008
  · exact holo_row_code129_index009
  · exact holo_row_code129_index010
  · exact holo_row_code129_index011
  · exact holo_row_code129_index012
  · exact holo_row_code129_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data
