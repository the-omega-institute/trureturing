/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/HoloCode032/Rows000To019
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code032 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/HoloCode032/Rows000To019.holo_rows_code032
   digest: Exact holo_rows_code032 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes032Data.Code032Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code032_index000 :
    HoloNaturalRow directData (32 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 32 0 30 (sortPair 0 30) 1
  · change directData.holoMaps[32]!.pairNumbers[0]! = 30
    rw [holo_numbers_code032]
    decide
  · exact row_decode_of_list_query directData 30 (sortPair 0 30) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 30) 0 0 0 2 32
      masks000 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[32]!.signs[0]! = 1
    rw [holo_signs_code032]
    decide
  · exact Or.inl rfl

theorem holo_row_code032_index001 :
    HoloNaturalRow directData (32 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 32 1 97 (sortPair 1 31) 1
  · change directData.holoMaps[32]!.pairNumbers[1]! = 97
    rw [holo_numbers_code032]
    decide
  · exact row_decode_of_list_query directData 97 (sortPair 1 31) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 31) 8 0 8 2 32
      masks001 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[32]!.signs[1]! = 1
    rw [holo_signs_code032]
    decide
  · exact Or.inl rfl

theorem holo_row_code032_index002 :
    HoloNaturalRow directData (32 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 32 2 163 (sortPair 2 32) 1
  · change directData.holoMaps[32]!.pairNumbers[2]! = 163
    rw [holo_numbers_code032]
    decide
  · exact row_decode_of_list_query directData 163 (sortPair 2 32) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 32) 8 8 8 10 32
      masks002 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[32]!.signs[2]! = 1
    rw [holo_signs_code032]
    decide
  · exact Or.inl rfl

theorem holo_row_code032_index003 :
    HoloNaturalRow directData (32 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 32 3 228 (sortPair 3 33) 1
  · change directData.holoMaps[32]!.pairNumbers[3]! = 228
    rw [holo_numbers_code032]
    decide
  · exact row_decode_of_list_query directData 228 (sortPair 3 33) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 33) 0 8 0 10 32
      masks003 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[32]!.signs[3]! = 1
    rw [holo_signs_code032]
    decide
  · exact Or.inl rfl

theorem holo_row_code032_index004 :
    HoloNaturalRow directData (32 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 32 4 292 (sortPair 4 34) 1
  · change directData.holoMaps[32]!.pairNumbers[4]! = 292
    rw [holo_numbers_code032]
    decide
  · exact row_decode_of_list_query directData 292 (sortPair 4 34) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 34) 4 0 4 2 32
      masks004 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[32]!.signs[4]! = 1
    rw [holo_signs_code032]
    decide
  · exact Or.inl rfl

theorem holo_row_code032_index005 :
    HoloNaturalRow directData (32 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 32 5 535 (sortPair 8 35) 1
  · change directData.holoMaps[32]!.pairNumbers[5]! = 535
    rw [holo_numbers_code032]
    decide
  · exact row_decode_of_list_query directData 535 (sortPair 8 35) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 8 35) 4 4 4 6 32
      masks008 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[32]!.signs[5]! = 1
    rw [holo_signs_code032]
    decide
  · exact Or.inl rfl

theorem holo_row_code032_index006 :
    HoloNaturalRow directData (32 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 32 6 762 (sortPair 12 36) 1
  · change directData.holoMaps[32]!.pairNumbers[6]! = 762
    rw [holo_numbers_code032]
    decide
  · exact row_decode_of_list_query directData 762 (sortPair 12 36) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 12 36) 0 4 0 6 32
      masks012 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[32]!.signs[6]! = 1
    rw [holo_signs_code032]
    decide
  · exact Or.inl rfl

theorem holo_row_code032_index007 :
    HoloNaturalRow directData (32 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 32 7 1822 (sortPair 37 46) 1
  · change directData.holoMaps[32]!.pairNumbers[7]! = 1822
    rw [holo_numbers_code032]
    decide
  · exact row_decode_of_list_query directData 1822 (sortPair 37 46) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 37 46) 1 0 1 2 32
      masks037 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[32]!.signs[7]! = 1
    rw [holo_signs_code032]
    decide
  · exact Or.inl rfl

theorem holo_row_code032_index008 :
    HoloNaturalRow directData (32 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 32 8 2077 (sortPair 47 56) 1
  · change directData.holoMaps[32]!.pairNumbers[8]! = 2077
    rw [holo_numbers_code032]
    decide
  · exact row_decode_of_list_query directData 2077 (sortPair 47 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 47 56) 1 1 1 3 32
      masks047 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[32]!.signs[8]! = 1
    rw [holo_signs_code032]
    decide
  · exact Or.inl rfl

theorem holo_row_code032_index009 :
    HoloNaturalRow directData (32 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 32 9 2232 (sortPair 57 66) 1
  · change directData.holoMaps[32]!.pairNumbers[9]! = 2232
    rw [holo_numbers_code032]
    decide
  · exact row_decode_of_list_query directData 2232 (sortPair 57 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 57 66) 0 1 0 3 32
      masks057 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[32]!.signs[9]! = 1
    rw [holo_signs_code032]
    decide
  · exact Or.inl rfl

theorem holo_row_code032_index010 :
    HoloNaturalRow directData (32 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 32 10 959 (sortPair 16 23) (-1)
  · change directData.holoMaps[32]!.pairNumbers[10]! = 959
    rw [holo_numbers_code032]
    decide
  · exact row_decode_of_list_query directData 959 (sortPair 16 23) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 16 23) 2 0 2 2 32
      masks016 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[32]!.signs[10]! = (-1)
    rw [holo_signs_code032]
    decide
  · exact Or.inr rfl

theorem holo_row_code032_index011 :
    HoloNaturalRow directData (32 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 32 11 1010 (sortPair 17 24) (-1)
  · change directData.holoMaps[32]!.pairNumbers[11]! = 1010
    rw [holo_numbers_code032]
    decide
  · exact row_decode_of_list_query directData 1010 (sortPair 17 24) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 17 24) 10 0 10 2 32
      masks017 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[32]!.signs[11]! = (-1)
    rw [holo_signs_code032]
    decide
  · exact Or.inr rfl

theorem holo_row_code032_index012 :
    HoloNaturalRow directData (32 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 32 12 1060 (sortPair 18 25) (-1)
  · change directData.holoMaps[32]!.pairNumbers[12]! = 1060
    rw [holo_numbers_code032]
    decide
  · exact row_decode_of_list_query directData 1060 (sortPair 18 25) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 18 25) 10 8 10 10 32
      masks018 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[32]!.signs[12]! = (-1)
    rw [holo_signs_code032]
    decide
  · exact Or.inr rfl

theorem holo_row_code032_index013 :
    HoloNaturalRow directData (32 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 32 13 1109 (sortPair 19 26) (-1)
  · change directData.holoMaps[32]!.pairNumbers[13]! = 1109
    rw [holo_numbers_code032]
    decide
  · exact row_decode_of_list_query directData 1109 (sortPair 19 26) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 19 26) 2 8 2 10 32
      masks019 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[32]!.signs[13]! = (-1)
    rw [holo_signs_code032]
    decide
  · exact Or.inr rfl

theorem holo_row_code032_index014 :
    HoloNaturalRow directData (32 : Fin 256) 14 := by
  apply holo_natural_row_of_queries directData 32 14 1157 (sortPair 20 27) (-1)
  · change directData.holoMaps[32]!.pairNumbers[14]! = 1157
    rw [holo_numbers_code032]
    decide
  · exact row_decode_of_list_query directData 1157 (sortPair 20 27) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 20 27) 6 0 6 2 32
      masks020 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[32]!.signs[14]! = (-1)
    rw [holo_signs_code032]
    decide
  · exact Or.inr rfl

theorem holo_row_code032_index015 :
    HoloNaturalRow directData (32 : Fin 256) 15 := by
  apply holo_natural_row_of_queries directData 32 15 1204 (sortPair 21 28) (-1)
  · change directData.holoMaps[32]!.pairNumbers[15]! = 1204
    rw [holo_numbers_code032]
    decide
  · exact row_decode_of_list_query directData 1204 (sortPair 21 28) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 21 28) 6 4 6 6 32
      masks021 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[32]!.signs[15]! = (-1)
    rw [holo_signs_code032]
    decide
  · exact Or.inr rfl

theorem holo_row_code032_index016 :
    HoloNaturalRow directData (32 : Fin 256) 16 := by
  apply holo_natural_row_of_queries directData 32 16 1250 (sortPair 22 29) (-1)
  · change directData.holoMaps[32]!.pairNumbers[16]! = 1250
    rw [holo_numbers_code032]
    decide
  · exact row_decode_of_list_query directData 1250 (sortPair 22 29) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 22 29) 2 4 2 6 32
      masks022 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[32]!.signs[16]! = (-1)
    rw [holo_signs_code032]
    decide
  · exact Or.inr rfl

theorem holo_row_code032_index017 :
    HoloNaturalRow directData (32 : Fin 256) 17 := by
  apply holo_natural_row_of_queries directData 32 17 2003 (sortPair 44 45) (-1)
  · change directData.holoMaps[32]!.pairNumbers[17]! = 2003
    rw [holo_numbers_code032]
    decide
  · exact row_decode_of_list_query directData 2003 (sortPair 44 45) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 44 45) 3 0 3 2 32
      masks044 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[32]!.signs[17]! = (-1)
    rw [holo_signs_code032]
    decide
  · exact Or.inr rfl

theorem holo_row_code032_index018 :
    HoloNaturalRow directData (32 : Fin 256) 18 := by
  apply holo_natural_row_of_queries directData 32 18 2188 (sortPair 54 55) (-1)
  · change directData.holoMaps[32]!.pairNumbers[18]! = 2188
    rw [holo_numbers_code032]
    decide
  · exact row_decode_of_list_query directData 2188 (sortPair 54 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 54 55) 3 1 3 3 32
      masks054 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[32]!.signs[18]! = (-1)
    rw [holo_signs_code032]
    decide
  · exact Or.inr rfl

theorem holo_row_code032_index019 :
    HoloNaturalRow directData (32 : Fin 256) 19 := by
  apply holo_natural_row_of_queries directData 32 19 2273 (sortPair 64 65) (-1)
  · change directData.holoMaps[32]!.pairNumbers[19]! = 2273
    rw [holo_numbers_code032]
    decide
  · exact row_decode_of_list_query directData 2273 (sortPair 64 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 64 65) 2 1 2 3 32
      masks064 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[32]!.signs[19]! = (-1)
    rw [holo_signs_code032]
    decide
  · exact Or.inr rfl

theorem holo_rows_code032 :
    ∀ i : Fin ((holoCoordinates directData).gram 32).dimension,
      HoloRowSound directData (32 : Fin 256) i := by
  apply holo_rows_of_natural directData 32 20 holo_dimension_code032
  intro j
  fin_cases j
  · exact holo_row_code032_index000
  · exact holo_row_code032_index001
  · exact holo_row_code032_index002
  · exact holo_row_code032_index003
  · exact holo_row_code032_index004
  · exact holo_row_code032_index005
  · exact holo_row_code032_index006
  · exact holo_row_code032_index007
  · exact holo_row_code032_index008
  · exact holo_row_code032_index009
  · exact holo_row_code032_index010
  · exact holo_row_code032_index011
  · exact holo_row_code032_index012
  · exact holo_row_code032_index013
  · exact holo_row_code032_index014
  · exact holo_row_code032_index015
  · exact holo_row_code032_index016
  · exact holo_row_code032_index017
  · exact holo_row_code032_index018
  · exact holo_row_code032_index019

end PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data
