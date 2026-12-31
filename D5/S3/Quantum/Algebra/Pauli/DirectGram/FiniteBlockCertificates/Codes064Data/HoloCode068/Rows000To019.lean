/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/HoloCode068/Rows000To019
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code068 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/HoloCode068/Rows000To019.holo_rows_code068
   digest: Exact holo_rows_code068 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes064Data.Code068Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code068_index000 :
    HoloNaturalRow directData (68 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 68 0 8 (sortPair 0 8) 1
  · change directData.holoMaps[68]!.pairNumbers[0]! = 8
    rw [holo_numbers_code068]
    decide
  · exact row_decode_of_list_query directData 8 (sortPair 0 8) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 8) 0 0 4 4 68
      masks000 masks008 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[68]!.signs[0]! = 1
    rw [holo_signs_code068]
    decide
  · exact Or.inl rfl

theorem holo_row_code068_index001 :
    HoloNaturalRow directData (68 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 68 1 75 (sortPair 1 9) 1
  · change directData.holoMaps[68]!.pairNumbers[1]! = 75
    rw [holo_numbers_code068]
    decide
  · exact row_decode_of_list_query directData 75 (sortPair 1 9) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 9) 8 0 12 4 68
      masks001 masks009 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[68]!.signs[1]! = 1
    rw [holo_signs_code068]
    decide
  · exact Or.inl rfl

theorem holo_row_code068_index002 :
    HoloNaturalRow directData (68 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 68 2 141 (sortPair 2 10) 1
  · change directData.holoMaps[68]!.pairNumbers[2]! = 141
    rw [holo_numbers_code068]
    decide
  · exact row_decode_of_list_query directData 141 (sortPair 2 10) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 10) 8 8 12 12 68
      masks002 masks010 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[68]!.signs[2]! = 1
    rw [holo_signs_code068]
    decide
  · exact Or.inl rfl

theorem holo_row_code068_index003 :
    HoloNaturalRow directData (68 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 68 3 206 (sortPair 3 11) 1
  · change directData.holoMaps[68]!.pairNumbers[3]! = 206
    rw [holo_numbers_code068]
    decide
  · exact row_decode_of_list_query directData 206 (sortPair 3 11) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 11) 0 8 4 12 68
      masks003 masks011 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[68]!.signs[3]! = 1
    rw [holo_signs_code068]
    decide
  · exact Or.inl rfl

theorem holo_row_code068_index004 :
    HoloNaturalRow directData (68 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 68 4 957 (sortPair 16 21) 1
  · change directData.holoMaps[68]!.pairNumbers[4]! = 957
    rw [holo_numbers_code068]
    decide
  · exact row_decode_of_list_query directData 957 (sortPair 16 21) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 16 21) 2 0 6 4 68
      masks016 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[68]!.signs[4]! = 1
    rw [holo_signs_code068]
    decide
  · exact Or.inl rfl

theorem holo_row_code068_index005 :
    HoloNaturalRow directData (68 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 68 5 1293 (sortPair 23 28) 1
  · change directData.holoMaps[68]!.pairNumbers[5]! = 1293
    rw [holo_numbers_code068]
    decide
  · exact row_decode_of_list_query directData 1293 (sortPair 23 28) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 23 28) 2 2 6 6 68
      masks023 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[68]!.signs[5]! = 1
    rw [holo_signs_code068]
    decide
  · exact Or.inl rfl

theorem holo_row_code068_index006 :
    HoloNaturalRow directData (68 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 68 6 1580 (sortPair 30 35) 1
  · change directData.holoMaps[68]!.pairNumbers[6]! = 1580
    rw [holo_numbers_code068]
    decide
  · exact row_decode_of_list_query directData 1580 (sortPair 30 35) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 30 35) 0 2 4 6 68
      masks030 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[68]!.signs[6]! = 1
    rw [holo_signs_code068]
    decide
  · exact Or.inl rfl

theorem holo_row_code068_index007 :
    HoloNaturalRow directData (68 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 68 7 1818 (sortPair 37 42) 1
  · change directData.holoMaps[68]!.pairNumbers[7]! = 1818
    rw [holo_numbers_code068]
    decide
  · exact row_decode_of_list_query directData 1818 (sortPair 37 42) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 37 42) 1 0 5 4 68
      masks037 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[68]!.signs[7]! = 1
    rw [holo_signs_code068]
    decide
  · exact Or.inl rfl

theorem holo_row_code068_index008 :
    HoloNaturalRow directData (68 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 68 8 2073 (sortPair 47 52) 1
  · change directData.holoMaps[68]!.pairNumbers[8]! = 2073
    rw [holo_numbers_code068]
    decide
  · exact row_decode_of_list_query directData 2073 (sortPair 47 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 47 52) 1 1 5 5 68
      masks047 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[68]!.signs[8]! = 1
    rw [holo_signs_code068]
    decide
  · exact Or.inl rfl

theorem holo_row_code068_index009 :
    HoloNaturalRow directData (68 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 68 9 2228 (sortPair 57 62) 1
  · change directData.holoMaps[68]!.pairNumbers[9]! = 2228
    rw [holo_numbers_code068]
    decide
  · exact row_decode_of_list_query directData 2228 (sortPair 57 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 57 62) 0 1 4 5 68
      masks057 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[68]!.signs[9]! = 1
    rw [holo_signs_code068]
    decide
  · exact Or.inl rfl

theorem holo_row_code068_index010 :
    HoloNaturalRow directData (68 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 68 10 270 (sortPair 4 12) (-1)
  · change directData.holoMaps[68]!.pairNumbers[10]! = 270
    rw [holo_numbers_code068]
    decide
  · exact row_decode_of_list_query directData 270 (sortPair 4 12) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 12) 4 0 0 4 68
      masks004 masks012 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[68]!.signs[10]! = (-1)
    rw [holo_signs_code068]
    decide
  · exact Or.inr rfl

theorem holo_row_code068_index011 :
    HoloNaturalRow directData (68 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 68 11 333 (sortPair 5 13) (-1)
  · change directData.holoMaps[68]!.pairNumbers[11]! = 333
    rw [holo_numbers_code068]
    decide
  · exact row_decode_of_list_query directData 333 (sortPair 5 13) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 13) 12 0 8 4 68
      masks005 masks013 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[68]!.signs[11]! = (-1)
    rw [holo_signs_code068]
    decide
  · exact Or.inr rfl

theorem holo_row_code068_index012 :
    HoloNaturalRow directData (68 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 68 12 395 (sortPair 6 14) (-1)
  · change directData.holoMaps[68]!.pairNumbers[12]! = 395
    rw [holo_numbers_code068]
    decide
  · exact row_decode_of_list_query directData 395 (sortPair 6 14) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 14) 12 8 8 12 68
      masks006 masks014 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[68]!.signs[12]! = (-1)
    rw [holo_signs_code068]
    decide
  · exact Or.inr rfl

theorem holo_row_code068_index013 :
    HoloNaturalRow directData (68 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 68 13 456 (sortPair 7 15) (-1)
  · change directData.holoMaps[68]!.pairNumbers[13]! = 456
    rw [holo_numbers_code068]
    decide
  · exact row_decode_of_list_query directData 456 (sortPair 7 15) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 15) 4 8 0 12 68
      masks007 masks015 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[68]!.signs[13]! = (-1)
    rw [holo_signs_code068]
    decide
  · exact Or.inr rfl

theorem holo_row_code068_index014 :
    HoloNaturalRow directData (68 : Fin 256) 14 := by
  apply holo_natural_row_of_queries directData 68 14 1152 (sortPair 20 22) (-1)
  · change directData.holoMaps[68]!.pairNumbers[14]! = 1152
    rw [holo_numbers_code068]
    decide
  · exact row_decode_of_list_query directData 1152 (sortPair 20 22) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 20 22) 6 0 2 4 68
      masks020 masks022 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[68]!.signs[14]! = (-1)
    rw [holo_signs_code068]
    decide
  · exact Or.inr rfl

theorem holo_row_code068_index015 :
    HoloNaturalRow directData (68 : Fin 256) 15 := by
  apply holo_natural_row_of_queries directData 68 15 1460 (sortPair 27 29) (-1)
  · change directData.holoMaps[68]!.pairNumbers[15]! = 1460
    rw [holo_numbers_code068]
    decide
  · exact row_decode_of_list_query directData 1460 (sortPair 27 29) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 27 29) 6 2 2 6 68
      masks027 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[68]!.signs[15]! = (-1)
    rw [holo_signs_code068]
    decide
  · exact Or.inr rfl

theorem holo_row_code068_index016 :
    HoloNaturalRow directData (68 : Fin 256) 16 := by
  apply holo_natural_row_of_queries directData 68 16 1719 (sortPair 34 36) (-1)
  · change directData.holoMaps[68]!.pairNumbers[16]! = 1719
    rw [holo_numbers_code068]
    decide
  · exact row_decode_of_list_query directData 1719 (sortPair 34 36) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 34 36) 4 2 0 6 68
      masks034 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[68]!.signs[16]! = (-1)
    rw [holo_signs_code068]
    decide
  · exact Or.inr rfl

theorem holo_row_code068_index017 :
    HoloNaturalRow directData (68 : Fin 256) 17 := by
  apply holo_natural_row_of_queries directData 68 17 1929 (sortPair 41 43) (-1)
  · change directData.holoMaps[68]!.pairNumbers[17]! = 1929
    rw [holo_numbers_code068]
    decide
  · exact row_decode_of_list_query directData 1929 (sortPair 41 43) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 41 43) 5 0 1 4 68
      masks041 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[68]!.signs[17]! = (-1)
    rw [holo_signs_code068]
    decide
  · exact Or.inr rfl

theorem holo_row_code068_index018 :
    HoloNaturalRow directData (68 : Fin 256) 18 := by
  apply holo_natural_row_of_queries directData 68 18 2144 (sortPair 51 53) (-1)
  · change directData.holoMaps[68]!.pairNumbers[18]! = 2144
    rw [holo_numbers_code068]
    decide
  · exact row_decode_of_list_query directData 2144 (sortPair 51 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 51 53) 5 1 1 5 68
      masks051 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[68]!.signs[18]! = (-1)
    rw [holo_signs_code068]
    decide
  · exact Or.inr rfl

theorem holo_row_code068_index019 :
    HoloNaturalRow directData (68 : Fin 256) 19 := by
  apply holo_natural_row_of_queries directData 68 19 2259 (sortPair 61 63) (-1)
  · change directData.holoMaps[68]!.pairNumbers[19]! = 2259
    rw [holo_numbers_code068]
    decide
  · exact row_decode_of_list_query directData 2259 (sortPair 61 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 61 63) 4 1 0 5 68
      masks061 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[68]!.signs[19]! = (-1)
    rw [holo_signs_code068]
    decide
  · exact Or.inr rfl

theorem holo_rows_code068 :
    ∀ i : Fin ((holoCoordinates directData).gram 68).dimension,
      HoloRowSound directData (68 : Fin 256) i := by
  apply holo_rows_of_natural directData 68 20 holo_dimension_code068
  intro j
  fin_cases j
  · exact holo_row_code068_index000
  · exact holo_row_code068_index001
  · exact holo_row_code068_index002
  · exact holo_row_code068_index003
  · exact holo_row_code068_index004
  · exact holo_row_code068_index005
  · exact holo_row_code068_index006
  · exact holo_row_code068_index007
  · exact holo_row_code068_index008
  · exact holo_row_code068_index009
  · exact holo_row_code068_index010
  · exact holo_row_code068_index011
  · exact holo_row_code068_index012
  · exact holo_row_code068_index013
  · exact holo_row_code068_index014
  · exact holo_row_code068_index015
  · exact holo_row_code068_index016
  · exact holo_row_code068_index017
  · exact holo_row_code068_index018
  · exact holo_row_code068_index019

end PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data
