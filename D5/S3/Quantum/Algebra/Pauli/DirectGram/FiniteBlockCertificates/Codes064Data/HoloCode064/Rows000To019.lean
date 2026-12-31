/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/HoloCode064/Rows000To019
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code064 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/HoloCode064/Rows000To019.holo_rows_code064
   digest: Exact holo_rows_code064 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes064Data.Code064Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code064_index000 :
    HoloNaturalRow directData (64 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 64 0 12 (sortPair 0 12) 1
  · change directData.holoMaps[64]!.pairNumbers[0]! = 12
    rw [holo_numbers_code064]
    decide
  · exact row_decode_of_list_query directData 12 (sortPair 0 12) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 12) 0 0 0 4 64
      masks000 masks012 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[64]!.signs[0]! = 1
    rw [holo_signs_code064]
    decide
  · exact Or.inl rfl

theorem holo_row_code064_index001 :
    HoloNaturalRow directData (64 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 64 1 79 (sortPair 1 13) 1
  · change directData.holoMaps[64]!.pairNumbers[1]! = 79
    rw [holo_numbers_code064]
    decide
  · exact row_decode_of_list_query directData 79 (sortPair 1 13) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 13) 8 0 8 4 64
      masks001 masks013 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[64]!.signs[1]! = 1
    rw [holo_signs_code064]
    decide
  · exact Or.inl rfl

theorem holo_row_code064_index002 :
    HoloNaturalRow directData (64 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 64 2 145 (sortPair 2 14) 1
  · change directData.holoMaps[64]!.pairNumbers[2]! = 145
    rw [holo_numbers_code064]
    decide
  · exact row_decode_of_list_query directData 145 (sortPair 2 14) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 14) 8 8 8 12 64
      masks002 masks014 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[64]!.signs[2]! = 1
    rw [holo_signs_code064]
    decide
  · exact Or.inl rfl

theorem holo_row_code064_index003 :
    HoloNaturalRow directData (64 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 64 3 210 (sortPair 3 15) 1
  · change directData.holoMaps[64]!.pairNumbers[3]! = 210
    rw [holo_numbers_code064]
    decide
  · exact row_decode_of_list_query directData 210 (sortPair 3 15) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 15) 0 8 0 12 64
      masks003 masks015 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[64]!.signs[3]! = 1
    rw [holo_signs_code064]
    decide
  · exact Or.inl rfl

theorem holo_row_code064_index004 :
    HoloNaturalRow directData (64 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 64 4 958 (sortPair 16 22) 1
  · change directData.holoMaps[64]!.pairNumbers[4]! = 958
    rw [holo_numbers_code064]
    decide
  · exact row_decode_of_list_query directData 958 (sortPair 16 22) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 16 22) 2 0 2 4 64
      masks016 masks022 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[64]!.signs[4]! = 1
    rw [holo_signs_code064]
    decide
  · exact Or.inl rfl

theorem holo_row_code064_index005 :
    HoloNaturalRow directData (64 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 64 5 1294 (sortPair 23 29) 1
  · change directData.holoMaps[64]!.pairNumbers[5]! = 1294
    rw [holo_numbers_code064]
    decide
  · exact row_decode_of_list_query directData 1294 (sortPair 23 29) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 23 29) 2 2 2 6 64
      masks023 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[64]!.signs[5]! = 1
    rw [holo_signs_code064]
    decide
  · exact Or.inl rfl

theorem holo_row_code064_index006 :
    HoloNaturalRow directData (64 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 64 6 1581 (sortPair 30 36) 1
  · change directData.holoMaps[64]!.pairNumbers[6]! = 1581
    rw [holo_numbers_code064]
    decide
  · exact row_decode_of_list_query directData 1581 (sortPair 30 36) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 30 36) 0 2 0 6 64
      masks030 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[64]!.signs[6]! = 1
    rw [holo_signs_code064]
    decide
  · exact Or.inl rfl

theorem holo_row_code064_index007 :
    HoloNaturalRow directData (64 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 64 7 1819 (sortPair 37 43) 1
  · change directData.holoMaps[64]!.pairNumbers[7]! = 1819
    rw [holo_numbers_code064]
    decide
  · exact row_decode_of_list_query directData 1819 (sortPair 37 43) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 37 43) 1 0 1 4 64
      masks037 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[64]!.signs[7]! = 1
    rw [holo_signs_code064]
    decide
  · exact Or.inl rfl

theorem holo_row_code064_index008 :
    HoloNaturalRow directData (64 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 64 8 2074 (sortPair 47 53) 1
  · change directData.holoMaps[64]!.pairNumbers[8]! = 2074
    rw [holo_numbers_code064]
    decide
  · exact row_decode_of_list_query directData 2074 (sortPair 47 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 47 53) 1 1 1 5 64
      masks047 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[64]!.signs[8]! = 1
    rw [holo_signs_code064]
    decide
  · exact Or.inl rfl

theorem holo_row_code064_index009 :
    HoloNaturalRow directData (64 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 64 9 2229 (sortPair 57 63) 1
  · change directData.holoMaps[64]!.pairNumbers[9]! = 2229
    rw [holo_numbers_code064]
    decide
  · exact row_decode_of_list_query directData 2229 (sortPair 57 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 57 63) 0 1 0 5 64
      masks057 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[64]!.signs[9]! = 1
    rw [holo_signs_code064]
    decide
  · exact Or.inl rfl

theorem holo_row_code064_index010 :
    HoloNaturalRow directData (64 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 64 10 266 (sortPair 4 8) (-1)
  · change directData.holoMaps[64]!.pairNumbers[10]! = 266
    rw [holo_numbers_code064]
    decide
  · exact row_decode_of_list_query directData 266 (sortPair 4 8) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 8) 4 0 4 4 64
      masks004 masks008 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[64]!.signs[10]! = (-1)
    rw [holo_signs_code064]
    decide
  · exact Or.inr rfl

theorem holo_row_code064_index011 :
    HoloNaturalRow directData (64 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 64 11 329 (sortPair 5 9) (-1)
  · change directData.holoMaps[64]!.pairNumbers[11]! = 329
    rw [holo_numbers_code064]
    decide
  · exact row_decode_of_list_query directData 329 (sortPair 5 9) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 9) 12 0 12 4 64
      masks005 masks009 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[64]!.signs[11]! = (-1)
    rw [holo_signs_code064]
    decide
  · exact Or.inr rfl

theorem holo_row_code064_index012 :
    HoloNaturalRow directData (64 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 64 12 391 (sortPair 6 10) (-1)
  · change directData.holoMaps[64]!.pairNumbers[12]! = 391
    rw [holo_numbers_code064]
    decide
  · exact row_decode_of_list_query directData 391 (sortPair 6 10) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 10) 12 8 12 12 64
      masks006 masks010 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[64]!.signs[12]! = (-1)
    rw [holo_signs_code064]
    decide
  · exact Or.inr rfl

theorem holo_row_code064_index013 :
    HoloNaturalRow directData (64 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 64 13 452 (sortPair 7 11) (-1)
  · change directData.holoMaps[64]!.pairNumbers[13]! = 452
    rw [holo_numbers_code064]
    decide
  · exact row_decode_of_list_query directData 452 (sortPair 7 11) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 11) 4 8 4 12 64
      masks007 masks011 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[64]!.signs[13]! = (-1)
    rw [holo_signs_code064]
    decide
  · exact Or.inr rfl

theorem holo_row_code064_index014 :
    HoloNaturalRow directData (64 : Fin 256) 14 := by
  apply holo_natural_row_of_queries directData 64 14 1151 (sortPair 20 21) (-1)
  · change directData.holoMaps[64]!.pairNumbers[14]! = 1151
    rw [holo_numbers_code064]
    decide
  · exact row_decode_of_list_query directData 1151 (sortPair 20 21) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 20 21) 6 0 6 4 64
      masks020 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[64]!.signs[14]! = (-1)
    rw [holo_signs_code064]
    decide
  · exact Or.inr rfl

theorem holo_row_code064_index015 :
    HoloNaturalRow directData (64 : Fin 256) 15 := by
  apply holo_natural_row_of_queries directData 64 15 1459 (sortPair 27 28) (-1)
  · change directData.holoMaps[64]!.pairNumbers[15]! = 1459
    rw [holo_numbers_code064]
    decide
  · exact row_decode_of_list_query directData 1459 (sortPair 27 28) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 27 28) 6 2 6 6 64
      masks027 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[64]!.signs[15]! = (-1)
    rw [holo_signs_code064]
    decide
  · exact Or.inr rfl

theorem holo_row_code064_index016 :
    HoloNaturalRow directData (64 : Fin 256) 16 := by
  apply holo_natural_row_of_queries directData 64 16 1718 (sortPair 34 35) (-1)
  · change directData.holoMaps[64]!.pairNumbers[16]! = 1718
    rw [holo_numbers_code064]
    decide
  · exact row_decode_of_list_query directData 1718 (sortPair 34 35) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 34 35) 4 2 4 6 64
      masks034 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[64]!.signs[16]! = (-1)
    rw [holo_signs_code064]
    decide
  · exact Or.inr rfl

theorem holo_row_code064_index017 :
    HoloNaturalRow directData (64 : Fin 256) 17 := by
  apply holo_natural_row_of_queries directData 64 17 1928 (sortPair 41 42) (-1)
  · change directData.holoMaps[64]!.pairNumbers[17]! = 1928
    rw [holo_numbers_code064]
    decide
  · exact row_decode_of_list_query directData 1928 (sortPair 41 42) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 41 42) 5 0 5 4 64
      masks041 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[64]!.signs[17]! = (-1)
    rw [holo_signs_code064]
    decide
  · exact Or.inr rfl

theorem holo_row_code064_index018 :
    HoloNaturalRow directData (64 : Fin 256) 18 := by
  apply holo_natural_row_of_queries directData 64 18 2143 (sortPair 51 52) (-1)
  · change directData.holoMaps[64]!.pairNumbers[18]! = 2143
    rw [holo_numbers_code064]
    decide
  · exact row_decode_of_list_query directData 2143 (sortPair 51 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 51 52) 5 1 5 5 64
      masks051 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[64]!.signs[18]! = (-1)
    rw [holo_signs_code064]
    decide
  · exact Or.inr rfl

theorem holo_row_code064_index019 :
    HoloNaturalRow directData (64 : Fin 256) 19 := by
  apply holo_natural_row_of_queries directData 64 19 2258 (sortPair 61 62) (-1)
  · change directData.holoMaps[64]!.pairNumbers[19]! = 2258
    rw [holo_numbers_code064]
    decide
  · exact row_decode_of_list_query directData 2258 (sortPair 61 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 61 62) 4 1 4 5 64
      masks061 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[64]!.signs[19]! = (-1)
    rw [holo_signs_code064]
    decide
  · exact Or.inr rfl

theorem holo_rows_code064 :
    ∀ i : Fin ((holoCoordinates directData).gram 64).dimension,
      HoloRowSound directData (64 : Fin 256) i := by
  apply holo_rows_of_natural directData 64 20 holo_dimension_code064
  intro j
  fin_cases j
  · exact holo_row_code064_index000
  · exact holo_row_code064_index001
  · exact holo_row_code064_index002
  · exact holo_row_code064_index003
  · exact holo_row_code064_index004
  · exact holo_row_code064_index005
  · exact holo_row_code064_index006
  · exact holo_row_code064_index007
  · exact holo_row_code064_index008
  · exact holo_row_code064_index009
  · exact holo_row_code064_index010
  · exact holo_row_code064_index011
  · exact holo_row_code064_index012
  · exact holo_row_code064_index013
  · exact holo_row_code064_index014
  · exact holo_row_code064_index015
  · exact holo_row_code064_index016
  · exact holo_row_code064_index017
  · exact holo_row_code064_index018
  · exact holo_row_code064_index019

end PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data
