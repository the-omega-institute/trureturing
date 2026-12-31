/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/HoloCode168/Rows000To013
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code168 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/HoloCode168/Rows000To013.holo_rows_code168
   digest: Exact holo_rows_code168 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes160Data.Code168Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code168_index000 :
    HoloNaturalRow directData (168 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 168 0 32 (sortPair 0 32) 1
  · change directData.holoMaps[168]!.pairNumbers[0]! = 32
    rw [holo_numbers_code168]
    decide
  · exact row_decode_of_list_query directData 32 (sortPair 0 32) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 32) 0 0 8 10 168
      masks000 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[168]!.signs[0]! = 1
    rw [holo_signs_code168]
    decide
  · exact Or.inl rfl

theorem holo_row_code168_index001 :
    HoloNaturalRow directData (168 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 168 1 161 (sortPair 2 30) 1
  · change directData.holoMaps[168]!.pairNumbers[1]! = 161
    rw [holo_numbers_code168]
    decide
  · exact row_decode_of_list_query directData 161 (sortPair 2 30) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 30) 8 8 0 2 168
      masks002 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[168]!.signs[1]! = 1
    rw [holo_signs_code168]
    decide
  · exact Or.inl rfl

theorem holo_row_code168_index002 :
    HoloNaturalRow directData (168 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 168 2 415 (sortPair 6 34) 1
  · change directData.holoMaps[168]!.pairNumbers[2]! = 415
    rw [holo_numbers_code168]
    decide
  · exact row_decode_of_list_query directData 415 (sortPair 6 34) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 34) 12 8 4 2 168
      masks006 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[168]!.signs[2]! = 1
    rw [holo_signs_code168]
    decide
  · exact Or.inl rfl

theorem holo_row_code168_index003 :
    HoloNaturalRow directData (168 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 168 3 650 (sortPair 10 35) 1
  · change directData.holoMaps[168]!.pairNumbers[3]! = 650
    rw [holo_numbers_code168]
    decide
  · exact row_decode_of_list_query directData 650 (sortPair 10 35) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 35) 12 12 4 6 168
      masks010 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[168]!.signs[3]! = 1
    rw [holo_signs_code168]
    decide
  · exact Or.inl rfl

theorem holo_row_code168_index004 :
    HoloNaturalRow directData (168 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 168 4 869 (sortPair 14 36) 1
  · change directData.holoMaps[168]!.pairNumbers[4]! = 869
    rw [holo_numbers_code168]
    decide
  · exact row_decode_of_list_query directData 869 (sortPair 14 36) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 36) 8 12 0 6 168
      masks014 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[168]!.signs[4]! = 1
    rw [holo_signs_code168]
    decide
  · exact Or.inl rfl

theorem holo_row_code168_index005 :
    HoloNaturalRow directData (168 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 168 5 1879 (sortPair 39 46) 1
  · change directData.holoMaps[168]!.pairNumbers[5]! = 1879
    rw [holo_numbers_code168]
    decide
  · exact row_decode_of_list_query directData 1879 (sortPair 39 46) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 39 46) 9 8 1 2 168
      masks039 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[168]!.signs[5]! = 1
    rw [holo_signs_code168]
    decide
  · exact Or.inl rfl

theorem holo_row_code168_index006 :
    HoloNaturalRow directData (168 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 168 6 2114 (sortPair 49 56) 1
  · change directData.holoMaps[168]!.pairNumbers[6]! = 2114
    rw [holo_numbers_code168]
    decide
  · exact row_decode_of_list_query directData 2114 (sortPair 49 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 49 56) 9 9 1 3 168
      masks049 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[168]!.signs[6]! = 1
    rw [holo_signs_code168]
    decide
  · exact Or.inl rfl

theorem holo_row_code168_index007 :
    HoloNaturalRow directData (168 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 168 7 2249 (sortPair 59 66) 1
  · change directData.holoMaps[168]!.pairNumbers[7]! = 2249
    rw [holo_numbers_code168]
    decide
  · exact row_decode_of_list_query directData 2249 (sortPair 59 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 59 66) 8 9 0 3 168
      masks059 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[168]!.signs[7]! = 1
    rw [holo_signs_code168]
    decide
  · exact Or.inl rfl

theorem holo_row_code168_index008 :
    HoloNaturalRow directData (168 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 168 8 99 (sortPair 1 33) (-1)
  · change directData.holoMaps[168]!.pairNumbers[8]! = 99
    rw [holo_numbers_code168]
    decide
  · exact row_decode_of_list_query directData 99 (sortPair 1 33) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 33) 8 0 0 10 168
      masks001 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[168]!.signs[8]! = (-1)
    rw [holo_signs_code168]
    decide
  · exact Or.inr rfl

theorem holo_row_code168_index009 :
    HoloNaturalRow directData (168 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 168 9 226 (sortPair 3 31) (-1)
  · change directData.holoMaps[168]!.pairNumbers[9]! = 226
    rw [holo_numbers_code168]
    decide
  · exact row_decode_of_list_query directData 226 (sortPair 3 31) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 31) 0 8 8 2 168
      masks003 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[168]!.signs[9]! = (-1)
    rw [holo_signs_code168]
    decide
  · exact Or.inr rfl

theorem holo_row_code168_index010 :
    HoloNaturalRow directData (168 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 168 10 1058 (sortPair 18 23) (-1)
  · change directData.holoMaps[168]!.pairNumbers[10]! = 1058
    rw [holo_numbers_code168]
    decide
  · exact row_decode_of_list_query directData 1058 (sortPair 18 23) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 18 23) 10 8 2 2 168
      masks018 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[168]!.signs[10]! = (-1)
    rw [holo_signs_code168]
    decide
  · exact Or.inr rfl

theorem holo_row_code168_index011 :
    HoloNaturalRow directData (168 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 168 11 961 (sortPair 16 25) (-1)
  · change directData.holoMaps[168]!.pairNumbers[11]! = 961
    rw [holo_numbers_code168]
    decide
  · exact row_decode_of_list_query directData 961 (sortPair 16 25) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 16 25) 2 0 10 10 168
      masks016 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[168]!.signs[11]! = (-1)
    rw [holo_signs_code168]
    decide
  · exact Or.inr rfl

theorem holo_row_code168_index012 :
    HoloNaturalRow directData (168 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 168 12 1107 (sortPair 19 24) 1
  · change directData.holoMaps[168]!.pairNumbers[12]! = 1107
    rw [holo_numbers_code168]
    decide
  · exact row_decode_of_list_query directData 1107 (sortPair 19 24) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 19 24) 2 8 10 2 168
      masks019 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[168]!.signs[12]! = 1
    rw [holo_signs_code168]
    decide
  · exact Or.inl rfl

theorem holo_row_code168_index013 :
    HoloNaturalRow directData (168 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 168 13 1012 (sortPair 17 26) 1
  · change directData.holoMaps[168]!.pairNumbers[13]! = 1012
    rw [holo_numbers_code168]
    decide
  · exact row_decode_of_list_query directData 1012 (sortPair 17 26) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 17 26) 10 0 2 10 168
      masks017 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[168]!.signs[13]! = 1
    rw [holo_signs_code168]
    decide
  · exact Or.inl rfl

theorem holo_rows_code168 :
    ∀ i : Fin ((holoCoordinates directData).gram 168).dimension,
      HoloRowSound directData (168 : Fin 256) i := by
  apply holo_rows_of_natural directData 168 14 holo_dimension_code168
  intro j
  fin_cases j
  · exact holo_row_code168_index000
  · exact holo_row_code168_index001
  · exact holo_row_code168_index002
  · exact holo_row_code168_index003
  · exact holo_row_code168_index004
  · exact holo_row_code168_index005
  · exact holo_row_code168_index006
  · exact holo_row_code168_index007
  · exact holo_row_code168_index008
  · exact holo_row_code168_index009
  · exact holo_row_code168_index010
  · exact holo_row_code168_index011
  · exact holo_row_code168_index012
  · exact holo_row_code168_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data
