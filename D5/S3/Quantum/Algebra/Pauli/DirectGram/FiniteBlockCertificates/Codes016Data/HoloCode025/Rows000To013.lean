/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/HoloCode025/Rows000To013
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code025 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/HoloCode025/Rows000To013.holo_rows_code025
   digest: Exact holo_rows_code025 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes016Data.Code025Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code025_index000 :
    HoloNaturalRow directData (25 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 25 0 48 (sortPair 0 48) 1
  · change directData.holoMaps[25]!.pairNumbers[0]! = 48
    rw [holo_numbers_code025]
    decide
  · exact row_decode_of_list_query directData 48 (sortPair 0 48) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 48) 0 0 9 1 25
      masks000 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[25]!.signs[0]! = 1
    rw [holo_signs_code025]
    decide
  · exact Or.inl rfl

theorem holo_row_code025_index001 :
    HoloNaturalRow directData (25 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 25 1 113 (sortPair 1 47) 1
  · change directData.holoMaps[25]!.pairNumbers[1]! = 113
    rw [holo_numbers_code025]
    decide
  · exact row_decode_of_list_query directData 113 (sortPair 1 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 47) 8 0 1 1 25
      masks001 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[25]!.signs[1]! = 1
    rw [holo_signs_code025]
    decide
  · exact Or.inl rfl

theorem holo_row_code025_index002 :
    HoloNaturalRow directData (25 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 25 2 371 (sortPair 5 51) 1
  · change directData.holoMaps[25]!.pairNumbers[2]! = 371
    rw [holo_numbers_code025]
    decide
  · exact row_decode_of_list_query directData 371 (sortPair 5 51) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 51) 12 0 5 1 25
      masks005 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[25]!.signs[2]! = 1
    rw [holo_signs_code025]
    decide
  · exact Or.inl rfl

theorem holo_row_code025_index003 :
    HoloNaturalRow directData (25 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 25 3 610 (sortPair 9 52) 1
  · change directData.holoMaps[25]!.pairNumbers[3]! = 610
    rw [holo_numbers_code025]
    decide
  · exact row_decode_of_list_query directData 610 (sortPair 9 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 9 52) 12 4 5 5 25
      masks009 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[25]!.signs[3]! = 1
    rw [holo_signs_code025]
    decide
  · exact Or.inl rfl

theorem holo_row_code025_index004 :
    HoloNaturalRow directData (25 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 25 4 833 (sortPair 13 53) 1
  · change directData.holoMaps[25]!.pairNumbers[4]! = 833
    rw [holo_numbers_code025]
    decide
  · exact row_decode_of_list_query directData 833 (sortPair 13 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 13 53) 8 4 1 5 25
      masks013 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[25]!.signs[4]! = 1
    rw [holo_signs_code025]
    decide
  · exact Or.inl rfl

theorem holo_row_code025_index005 :
    HoloNaturalRow directData (25 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 25 5 1040 (sortPair 17 54) 1
  · change directData.holoMaps[25]!.pairNumbers[5]! = 1040
    rw [holo_numbers_code025]
    decide
  · exact row_decode_of_list_query directData 1040 (sortPair 17 54) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 17 54) 10 0 3 1 25
      masks017 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[25]!.signs[5]! = 1
    rw [holo_signs_code025]
    decide
  · exact Or.inl rfl

theorem holo_row_code025_index006 :
    HoloNaturalRow directData (25 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 25 6 1363 (sortPair 24 55) 1
  · change directData.holoMaps[25]!.pairNumbers[6]! = 1363
    rw [holo_numbers_code025]
    decide
  · exact row_decode_of_list_query directData 1363 (sortPair 24 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 24 55) 10 2 3 3 25
      masks024 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[25]!.signs[6]! = 1
    rw [holo_signs_code025]
    decide
  · exact Or.inl rfl

theorem holo_row_code025_index007 :
    HoloNaturalRow directData (25 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 25 7 1637 (sortPair 31 56) 1
  · change directData.holoMaps[25]!.pairNumbers[7]! = 1637
    rw [holo_numbers_code025]
    decide
  · exact row_decode_of_list_query directData 1637 (sortPair 31 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 31 56) 8 2 1 3 25
      masks031 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[25]!.signs[7]! = 1
    rw [holo_signs_code025]
    decide
  · exact Or.inl rfl

theorem holo_row_code025_index008 :
    HoloNaturalRow directData (25 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 25 8 181 (sortPair 2 50) 1
  · change directData.holoMaps[25]!.pairNumbers[8]! = 181
    rw [holo_numbers_code025]
    decide
  · exact row_decode_of_list_query directData 181 (sortPair 2 50) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 50) 8 8 1 9 25
      masks002 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[25]!.signs[8]! = 1
    rw [holo_signs_code025]
    decide
  · exact Or.inl rfl

theorem holo_row_code025_index009 :
    HoloNaturalRow directData (25 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 25 9 244 (sortPair 3 49) 1
  · change directData.holoMaps[25]!.pairNumbers[9]! = 244
    rw [holo_numbers_code025]
    decide
  · exact row_decode_of_list_query directData 244 (sortPair 3 49) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 49) 0 8 9 9 25
      masks003 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[25]!.signs[9]! = 1
    rw [holo_signs_code025]
    decide
  · exact Or.inl rfl

theorem holo_row_code025_index010 :
    HoloNaturalRow directData (25 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 25 10 1834 (sortPair 37 58) (-1)
  · change directData.holoMaps[25]!.pairNumbers[10]! = 1834
    rw [holo_numbers_code025]
    decide
  · exact row_decode_of_list_query directData 1834 (sortPair 37 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 37 58) 1 0 8 1 25
      masks037 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[25]!.signs[10]! = (-1)
    rw [holo_signs_code025]
    decide
  · exact Or.inr rfl

theorem holo_row_code025_index011 :
    HoloNaturalRow directData (25 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 25 11 1862 (sortPair 38 57) (-1)
  · change directData.holoMaps[25]!.pairNumbers[11]! = 1862
    rw [holo_numbers_code025]
    decide
  · exact row_decode_of_list_query directData 1862 (sortPair 38 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 38 57) 9 0 0 1 25
      masks038 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[25]!.signs[11]! = (-1)
    rw [holo_signs_code025]
    decide
  · exact Or.inr rfl

theorem holo_row_code025_index012 :
    HoloNaturalRow directData (25 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 25 12 1893 (sortPair 39 60) (-1)
  · change directData.holoMaps[25]!.pairNumbers[12]! = 1893
    rw [holo_numbers_code025]
    decide
  · exact row_decode_of_list_query directData 1893 (sortPair 39 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 39 60) 9 8 0 9 25
      masks039 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[25]!.signs[12]! = (-1)
    rw [holo_signs_code025]
    decide
  · exact Or.inr rfl

theorem holo_row_code025_index013 :
    HoloNaturalRow directData (25 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 25 13 1919 (sortPair 40 59) (-1)
  · change directData.holoMaps[25]!.pairNumbers[13]! = 1919
    rw [holo_numbers_code025]
    decide
  · exact row_decode_of_list_query directData 1919 (sortPair 40 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 40 59) 1 8 8 9 25
      masks040 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[25]!.signs[13]! = (-1)
    rw [holo_signs_code025]
    decide
  · exact Or.inr rfl

theorem holo_rows_code025 :
    ∀ i : Fin ((holoCoordinates directData).gram 25).dimension,
      HoloRowSound directData (25 : Fin 256) i := by
  apply holo_rows_of_natural directData 25 14 holo_dimension_code025
  intro j
  fin_cases j
  · exact holo_row_code025_index000
  · exact holo_row_code025_index001
  · exact holo_row_code025_index002
  · exact holo_row_code025_index003
  · exact holo_row_code025_index004
  · exact holo_row_code025_index005
  · exact holo_row_code025_index006
  · exact holo_row_code025_index007
  · exact holo_row_code025_index008
  · exact holo_row_code025_index009
  · exact holo_row_code025_index010
  · exact holo_row_code025_index011
  · exact holo_row_code025_index012
  · exact holo_row_code025_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data
