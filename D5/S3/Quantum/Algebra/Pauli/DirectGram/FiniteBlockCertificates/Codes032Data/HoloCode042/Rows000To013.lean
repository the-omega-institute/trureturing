/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/HoloCode042/Rows000To013
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code042 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/HoloCode042/Rows000To013.holo_rows_code042
   digest: Exact holo_rows_code042 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes032Data.Code042Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code042_index000 :
    HoloNaturalRow directData (42 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 42 0 24 (sortPair 0 24) 1
  · change directData.holoMaps[42]!.pairNumbers[0]! = 24
    rw [holo_numbers_code042]
    decide
  · exact row_decode_of_list_query directData 24 (sortPair 0 24) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 24) 0 0 10 2 42
      masks000 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[42]!.signs[0]! = 1
    rw [holo_signs_code042]
    decide
  · exact Or.inl rfl

theorem holo_row_code042_index001 :
    HoloNaturalRow directData (42 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 42 1 89 (sortPair 1 23) 1
  · change directData.holoMaps[42]!.pairNumbers[1]! = 89
    rw [holo_numbers_code042]
    decide
  · exact row_decode_of_list_query directData 89 (sortPair 1 23) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 23) 8 0 2 2 42
      masks001 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[42]!.signs[1]! = 1
    rw [holo_signs_code042]
    decide
  · exact Or.inl rfl

theorem holo_row_code042_index002 :
    HoloNaturalRow directData (42 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 42 2 347 (sortPair 5 27) 1
  · change directData.holoMaps[42]!.pairNumbers[2]! = 347
    rw [holo_numbers_code042]
    decide
  · exact row_decode_of_list_query directData 347 (sortPair 5 27) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 27) 12 0 6 2 42
      masks005 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[42]!.signs[2]! = 1
    rw [holo_signs_code042]
    decide
  · exact Or.inl rfl

theorem holo_row_code042_index003 :
    HoloNaturalRow directData (42 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 42 3 586 (sortPair 9 28) 1
  · change directData.holoMaps[42]!.pairNumbers[3]! = 586
    rw [holo_numbers_code042]
    decide
  · exact row_decode_of_list_query directData 586 (sortPair 9 28) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 9 28) 12 4 6 6 42
      masks009 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[42]!.signs[3]! = 1
    rw [holo_signs_code042]
    decide
  · exact Or.inl rfl

theorem holo_row_code042_index004 :
    HoloNaturalRow directData (42 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 42 4 809 (sortPair 13 29) 1
  · change directData.holoMaps[42]!.pairNumbers[4]! = 809
    rw [holo_numbers_code042]
    decide
  · exact row_decode_of_list_query directData 809 (sortPair 13 29) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 13 29) 8 4 2 6 42
      masks013 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[42]!.signs[4]! = 1
    rw [holo_signs_code042]
    decide
  · exact Or.inl rfl

theorem holo_row_code042_index005 :
    HoloNaturalRow directData (42 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 42 5 1850 (sortPair 38 45) 1
  · change directData.holoMaps[42]!.pairNumbers[5]! = 1850
    rw [holo_numbers_code042]
    decide
  · exact row_decode_of_list_query directData 1850 (sortPair 38 45) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 38 45) 9 0 3 2 42
      masks038 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[42]!.signs[5]! = 1
    rw [holo_signs_code042]
    decide
  · exact Or.inl rfl

theorem holo_row_code042_index006 :
    HoloNaturalRow directData (42 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 42 6 2095 (sortPair 48 55) 1
  · change directData.holoMaps[42]!.pairNumbers[6]! = 2095
    rw [holo_numbers_code042]
    decide
  · exact row_decode_of_list_query directData 2095 (sortPair 48 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 48 55) 9 1 3 3 42
      masks048 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[42]!.signs[6]! = 1
    rw [holo_signs_code042]
    decide
  · exact Or.inl rfl

theorem holo_row_code042_index007 :
    HoloNaturalRow directData (42 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 42 7 2240 (sortPair 58 65) 1
  · change directData.holoMaps[42]!.pairNumbers[7]! = 2240
    rw [holo_numbers_code042]
    decide
  · exact row_decode_of_list_query directData 2240 (sortPair 58 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 58 65) 8 1 2 3 42
      masks058 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[42]!.signs[7]! = 1
    rw [holo_signs_code042]
    decide
  · exact Or.inl rfl

theorem holo_row_code042_index008 :
    HoloNaturalRow directData (42 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 42 8 157 (sortPair 2 26) 1
  · change directData.holoMaps[42]!.pairNumbers[8]! = 157
    rw [holo_numbers_code042]
    decide
  · exact row_decode_of_list_query directData 157 (sortPair 2 26) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 26) 8 8 2 10 42
      masks002 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[42]!.signs[8]! = 1
    rw [holo_signs_code042]
    decide
  · exact Or.inl rfl

theorem holo_row_code042_index009 :
    HoloNaturalRow directData (42 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 42 9 220 (sortPair 3 25) 1
  · change directData.holoMaps[42]!.pairNumbers[9]! = 220
    rw [holo_numbers_code042]
    decide
  · exact row_decode_of_list_query directData 220 (sortPair 3 25) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 25) 0 8 10 10 42
      masks003 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[42]!.signs[9]! = 1
    rw [holo_signs_code042]
    decide
  · exact Or.inl rfl

theorem holo_row_code042_index010 :
    HoloNaturalRow directData (42 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 42 10 967 (sortPair 16 31) (-1)
  · change directData.holoMaps[42]!.pairNumbers[10]! = 967
    rw [holo_numbers_code042]
    decide
  · exact row_decode_of_list_query directData 967 (sortPair 16 31) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 16 31) 2 0 8 2 42
      masks016 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[42]!.signs[10]! = (-1)
    rw [holo_signs_code042]
    decide
  · exact Or.inr rfl

theorem holo_row_code042_index011 :
    HoloNaturalRow directData (42 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 42 11 1016 (sortPair 17 30) (-1)
  · change directData.holoMaps[42]!.pairNumbers[11]! = 1016
    rw [holo_numbers_code042]
    decide
  · exact row_decode_of_list_query directData 1016 (sortPair 17 30) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 17 30) 10 0 0 2 42
      masks017 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[42]!.signs[11]! = (-1)
    rw [holo_signs_code042]
    decide
  · exact Or.inr rfl

theorem holo_row_code042_index012 :
    HoloNaturalRow directData (42 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 42 12 1068 (sortPair 18 33) (-1)
  · change directData.holoMaps[42]!.pairNumbers[12]! = 1068
    rw [holo_numbers_code042]
    decide
  · exact row_decode_of_list_query directData 1068 (sortPair 18 33) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 18 33) 10 8 0 10 42
      masks018 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[42]!.signs[12]! = (-1)
    rw [holo_signs_code042]
    decide
  · exact Or.inr rfl

theorem holo_row_code042_index013 :
    HoloNaturalRow directData (42 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 42 13 1115 (sortPair 19 32) (-1)
  · change directData.holoMaps[42]!.pairNumbers[13]! = 1115
    rw [holo_numbers_code042]
    decide
  · exact row_decode_of_list_query directData 1115 (sortPair 19 32) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 19 32) 2 8 8 10 42
      masks019 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[42]!.signs[13]! = (-1)
    rw [holo_signs_code042]
    decide
  · exact Or.inr rfl

theorem holo_rows_code042 :
    ∀ i : Fin ((holoCoordinates directData).gram 42).dimension,
      HoloRowSound directData (42 : Fin 256) i := by
  apply holo_rows_of_natural directData 42 14 holo_dimension_code042
  intro j
  fin_cases j
  · exact holo_row_code042_index000
  · exact holo_row_code042_index001
  · exact holo_row_code042_index002
  · exact holo_row_code042_index003
  · exact holo_row_code042_index004
  · exact holo_row_code042_index005
  · exact holo_row_code042_index006
  · exact holo_row_code042_index007
  · exact holo_row_code042_index008
  · exact holo_row_code042_index009
  · exact holo_row_code042_index010
  · exact holo_row_code042_index011
  · exact holo_row_code042_index012
  · exact holo_row_code042_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data
