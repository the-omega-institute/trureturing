/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/HoloCode017/Rows000To019
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code017 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/HoloCode017/Rows000To019.holo_rows_code017
   digest: Exact holo_rows_code017 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes016Data.Code017Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code017_index000 :
    HoloNaturalRow directData (17 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 17 0 47 (sortPair 0 47) 1
  · change directData.holoMaps[17]!.pairNumbers[0]! = 47
    rw [holo_numbers_code017]
    decide
  · exact row_decode_of_list_query directData 47 (sortPair 0 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 47) 0 0 1 1 17
      masks000 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[17]!.signs[0]! = 1
    rw [holo_signs_code017]
    decide
  · exact Or.inl rfl

theorem holo_row_code017_index001 :
    HoloNaturalRow directData (17 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 17 1 114 (sortPair 1 48) 1
  · change directData.holoMaps[17]!.pairNumbers[1]! = 114
    rw [holo_numbers_code017]
    decide
  · exact row_decode_of_list_query directData 114 (sortPair 1 48) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 48) 8 0 9 1 17
      masks001 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[17]!.signs[1]! = 1
    rw [holo_signs_code017]
    decide
  · exact Or.inl rfl

theorem holo_row_code017_index002 :
    HoloNaturalRow directData (17 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 17 2 180 (sortPair 2 49) 1
  · change directData.holoMaps[17]!.pairNumbers[2]! = 180
    rw [holo_numbers_code017]
    decide
  · exact row_decode_of_list_query directData 180 (sortPair 2 49) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 49) 8 8 9 9 17
      masks002 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[17]!.signs[2]! = 1
    rw [holo_signs_code017]
    decide
  · exact Or.inl rfl

theorem holo_row_code017_index003 :
    HoloNaturalRow directData (17 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 17 3 245 (sortPair 3 50) 1
  · change directData.holoMaps[17]!.pairNumbers[3]! = 245
    rw [holo_numbers_code017]
    decide
  · exact row_decode_of_list_query directData 245 (sortPair 3 50) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 50) 0 8 1 9 17
      masks003 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[17]!.signs[3]! = 1
    rw [holo_signs_code017]
    decide
  · exact Or.inl rfl

theorem holo_row_code017_index004 :
    HoloNaturalRow directData (17 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 17 4 309 (sortPair 4 51) 1
  · change directData.holoMaps[17]!.pairNumbers[4]! = 309
    rw [holo_numbers_code017]
    decide
  · exact row_decode_of_list_query directData 309 (sortPair 4 51) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 51) 4 0 5 1 17
      masks004 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[17]!.signs[4]! = 1
    rw [holo_signs_code017]
    decide
  · exact Or.inl rfl

theorem holo_row_code017_index005 :
    HoloNaturalRow directData (17 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 17 5 552 (sortPair 8 52) 1
  · change directData.holoMaps[17]!.pairNumbers[5]! = 552
    rw [holo_numbers_code017]
    decide
  · exact row_decode_of_list_query directData 552 (sortPair 8 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 8 52) 4 4 5 5 17
      masks008 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[17]!.signs[5]! = 1
    rw [holo_signs_code017]
    decide
  · exact Or.inl rfl

theorem holo_row_code017_index006 :
    HoloNaturalRow directData (17 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 17 6 779 (sortPair 12 53) 1
  · change directData.holoMaps[17]!.pairNumbers[6]! = 779
    rw [holo_numbers_code017]
    decide
  · exact row_decode_of_list_query directData 779 (sortPair 12 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 12 53) 0 4 1 5 17
      masks012 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[17]!.signs[6]! = 1
    rw [holo_signs_code017]
    decide
  · exact Or.inl rfl

theorem holo_row_code017_index007 :
    HoloNaturalRow directData (17 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 17 7 990 (sortPair 16 54) 1
  · change directData.holoMaps[17]!.pairNumbers[7]! = 990
    rw [holo_numbers_code017]
    decide
  · exact row_decode_of_list_query directData 990 (sortPair 16 54) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 16 54) 2 0 3 1 17
      masks016 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[17]!.signs[7]! = 1
    rw [holo_signs_code017]
    decide
  · exact Or.inl rfl

theorem holo_row_code017_index008 :
    HoloNaturalRow directData (17 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 17 8 1320 (sortPair 23 55) 1
  · change directData.holoMaps[17]!.pairNumbers[8]! = 1320
    rw [holo_numbers_code017]
    decide
  · exact row_decode_of_list_query directData 1320 (sortPair 23 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 23 55) 2 2 3 3 17
      masks023 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[17]!.signs[8]! = 1
    rw [holo_signs_code017]
    decide
  · exact Or.inl rfl

theorem holo_row_code017_index009 :
    HoloNaturalRow directData (17 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 17 9 1601 (sortPair 30 56) 1
  · change directData.holoMaps[17]!.pairNumbers[9]! = 1601
    rw [holo_numbers_code017]
    decide
  · exact row_decode_of_list_query directData 1601 (sortPair 30 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 30 56) 0 2 1 3 17
      masks030 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[17]!.signs[9]! = 1
    rw [holo_signs_code017]
    decide
  · exact Or.inl rfl

theorem holo_row_code017_index010 :
    HoloNaturalRow directData (17 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 17 10 1833 (sortPair 37 57) (-1)
  · change directData.holoMaps[17]!.pairNumbers[10]! = 1833
    rw [holo_numbers_code017]
    decide
  · exact row_decode_of_list_query directData 1833 (sortPair 37 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 37 57) 1 0 0 1 17
      masks037 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[17]!.signs[10]! = (-1)
    rw [holo_signs_code017]
    decide
  · exact Or.inr rfl

theorem holo_row_code017_index011 :
    HoloNaturalRow directData (17 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 17 11 1863 (sortPair 38 58) (-1)
  · change directData.holoMaps[17]!.pairNumbers[11]! = 1863
    rw [holo_numbers_code017]
    decide
  · exact row_decode_of_list_query directData 1863 (sortPair 38 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 38 58) 9 0 8 1 17
      masks038 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[17]!.signs[11]! = (-1)
    rw [holo_signs_code017]
    decide
  · exact Or.inr rfl

theorem holo_row_code017_index012 :
    HoloNaturalRow directData (17 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 17 12 1892 (sortPair 39 59) (-1)
  · change directData.holoMaps[17]!.pairNumbers[12]! = 1892
    rw [holo_numbers_code017]
    decide
  · exact row_decode_of_list_query directData 1892 (sortPair 39 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 39 59) 9 8 8 9 17
      masks039 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[17]!.signs[12]! = (-1)
    rw [holo_signs_code017]
    decide
  · exact Or.inr rfl

theorem holo_row_code017_index013 :
    HoloNaturalRow directData (17 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 17 13 1920 (sortPair 40 60) (-1)
  · change directData.holoMaps[17]!.pairNumbers[13]! = 1920
    rw [holo_numbers_code017]
    decide
  · exact row_decode_of_list_query directData 1920 (sortPair 40 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 40 60) 1 8 0 9 17
      masks040 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[17]!.signs[13]! = (-1)
    rw [holo_signs_code017]
    decide
  · exact Or.inr rfl

theorem holo_row_code017_index014 :
    HoloNaturalRow directData (17 : Fin 256) 14 := by
  apply holo_natural_row_of_queries directData 17 14 1947 (sortPair 41 61) (-1)
  · change directData.holoMaps[17]!.pairNumbers[14]! = 1947
    rw [holo_numbers_code017]
    decide
  · exact row_decode_of_list_query directData 1947 (sortPair 41 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 41 61) 5 0 4 1 17
      masks041 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[17]!.signs[14]! = (-1)
    rw [holo_signs_code017]
    decide
  · exact Or.inr rfl

theorem holo_row_code017_index015 :
    HoloNaturalRow directData (17 : Fin 256) 15 := by
  apply holo_natural_row_of_queries directData 17 15 1973 (sortPair 42 62) (-1)
  · change directData.holoMaps[17]!.pairNumbers[15]! = 1973
    rw [holo_numbers_code017]
    decide
  · exact row_decode_of_list_query directData 1973 (sortPair 42 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 42 62) 5 4 4 5 17
      masks042 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[17]!.signs[15]! = (-1)
    rw [holo_signs_code017]
    decide
  · exact Or.inr rfl

theorem holo_row_code017_index016 :
    HoloNaturalRow directData (17 : Fin 256) 16 := by
  apply holo_natural_row_of_queries directData 17 16 1998 (sortPair 43 63) (-1)
  · change directData.holoMaps[17]!.pairNumbers[16]! = 1998
    rw [holo_numbers_code017]
    decide
  · exact row_decode_of_list_query directData 1998 (sortPair 43 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 43 63) 1 4 0 5 17
      masks043 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[17]!.signs[16]! = (-1)
    rw [holo_signs_code017]
    decide
  · exact Or.inr rfl

theorem holo_row_code017_index017 :
    HoloNaturalRow directData (17 : Fin 256) 17 := by
  apply holo_natural_row_of_queries directData 17 17 2022 (sortPair 44 64) (-1)
  · change directData.holoMaps[17]!.pairNumbers[17]! = 2022
    rw [holo_numbers_code017]
    decide
  · exact row_decode_of_list_query directData 2022 (sortPair 44 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 44 64) 3 0 2 1 17
      masks044 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[17]!.signs[17]! = (-1)
    rw [holo_signs_code017]
    decide
  · exact Or.inr rfl

theorem holo_row_code017_index018 :
    HoloNaturalRow directData (17 : Fin 256) 18 := by
  apply holo_natural_row_of_queries directData 17 18 2045 (sortPair 45 65) (-1)
  · change directData.holoMaps[17]!.pairNumbers[18]! = 2045
    rw [holo_numbers_code017]
    decide
  · exact row_decode_of_list_query directData 2045 (sortPair 45 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 45 65) 3 2 2 3 17
      masks045 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[17]!.signs[18]! = (-1)
    rw [holo_signs_code017]
    decide
  · exact Or.inr rfl

theorem holo_row_code017_index019 :
    HoloNaturalRow directData (17 : Fin 256) 19 := by
  apply holo_natural_row_of_queries directData 17 19 2067 (sortPair 46 66) (-1)
  · change directData.holoMaps[17]!.pairNumbers[19]! = 2067
    rw [holo_numbers_code017]
    decide
  · exact row_decode_of_list_query directData 2067 (sortPair 46 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 46 66) 1 2 0 3 17
      masks046 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[17]!.signs[19]! = (-1)
    rw [holo_signs_code017]
    decide
  · exact Or.inr rfl

theorem holo_rows_code017 :
    ∀ i : Fin ((holoCoordinates directData).gram 17).dimension,
      HoloRowSound directData (17 : Fin 256) i := by
  apply holo_rows_of_natural directData 17 20 holo_dimension_code017
  intro j
  fin_cases j
  · exact holo_row_code017_index000
  · exact holo_row_code017_index001
  · exact holo_row_code017_index002
  · exact holo_row_code017_index003
  · exact holo_row_code017_index004
  · exact holo_row_code017_index005
  · exact holo_row_code017_index006
  · exact holo_row_code017_index007
  · exact holo_row_code017_index008
  · exact holo_row_code017_index009
  · exact holo_row_code017_index010
  · exact holo_row_code017_index011
  · exact holo_row_code017_index012
  · exact holo_row_code017_index013
  · exact holo_row_code017_index014
  · exact holo_row_code017_index015
  · exact holo_row_code017_index016
  · exact holo_row_code017_index017
  · exact holo_row_code017_index018
  · exact holo_row_code017_index019

end PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data
