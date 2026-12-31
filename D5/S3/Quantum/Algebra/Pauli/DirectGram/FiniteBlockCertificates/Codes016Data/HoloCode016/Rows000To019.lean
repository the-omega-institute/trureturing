/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/HoloCode016/Rows000To019
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code016 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/HoloCode016/Rows000To019.holo_rows_code016
   digest: Exact holo_rows_code016 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes016Data.Code016Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code016_index000 :
    HoloNaturalRow directData (16 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 16 0 57 (sortPair 0 57) 1
  · change directData.holoMaps[16]!.pairNumbers[0]! = 57
    rw [holo_numbers_code016]
    decide
  · exact row_decode_of_list_query directData 57 (sortPair 0 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 57) 0 0 0 1 16
      masks000 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[16]!.signs[0]! = 1
    rw [holo_signs_code016]
    decide
  · exact Or.inl rfl

theorem holo_row_code016_index001 :
    HoloNaturalRow directData (16 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 16 1 124 (sortPair 1 58) 1
  · change directData.holoMaps[16]!.pairNumbers[1]! = 124
    rw [holo_numbers_code016]
    decide
  · exact row_decode_of_list_query directData 124 (sortPair 1 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 58) 8 0 8 1 16
      masks001 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[16]!.signs[1]! = 1
    rw [holo_signs_code016]
    decide
  · exact Or.inl rfl

theorem holo_row_code016_index002 :
    HoloNaturalRow directData (16 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 16 2 190 (sortPair 2 59) 1
  · change directData.holoMaps[16]!.pairNumbers[2]! = 190
    rw [holo_numbers_code016]
    decide
  · exact row_decode_of_list_query directData 190 (sortPair 2 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 59) 8 8 8 9 16
      masks002 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[16]!.signs[2]! = 1
    rw [holo_signs_code016]
    decide
  · exact Or.inl rfl

theorem holo_row_code016_index003 :
    HoloNaturalRow directData (16 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 16 3 255 (sortPair 3 60) 1
  · change directData.holoMaps[16]!.pairNumbers[3]! = 255
    rw [holo_numbers_code016]
    decide
  · exact row_decode_of_list_query directData 255 (sortPair 3 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 60) 0 8 0 9 16
      masks003 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[16]!.signs[3]! = 1
    rw [holo_signs_code016]
    decide
  · exact Or.inl rfl

theorem holo_row_code016_index004 :
    HoloNaturalRow directData (16 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 16 4 319 (sortPair 4 61) 1
  · change directData.holoMaps[16]!.pairNumbers[4]! = 319
    rw [holo_numbers_code016]
    decide
  · exact row_decode_of_list_query directData 319 (sortPair 4 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 61) 4 0 4 1 16
      masks004 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[16]!.signs[4]! = 1
    rw [holo_signs_code016]
    decide
  · exact Or.inl rfl

theorem holo_row_code016_index005 :
    HoloNaturalRow directData (16 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 16 5 562 (sortPair 8 62) 1
  · change directData.holoMaps[16]!.pairNumbers[5]! = 562
    rw [holo_numbers_code016]
    decide
  · exact row_decode_of_list_query directData 562 (sortPair 8 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 8 62) 4 4 4 5 16
      masks008 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[16]!.signs[5]! = 1
    rw [holo_signs_code016]
    decide
  · exact Or.inl rfl

theorem holo_row_code016_index006 :
    HoloNaturalRow directData (16 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 16 6 789 (sortPair 12 63) 1
  · change directData.holoMaps[16]!.pairNumbers[6]! = 789
    rw [holo_numbers_code016]
    decide
  · exact row_decode_of_list_query directData 789 (sortPair 12 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 12 63) 0 4 0 5 16
      masks012 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[16]!.signs[6]! = 1
    rw [holo_signs_code016]
    decide
  · exact Or.inl rfl

theorem holo_row_code016_index007 :
    HoloNaturalRow directData (16 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 16 7 1000 (sortPair 16 64) 1
  · change directData.holoMaps[16]!.pairNumbers[7]! = 1000
    rw [holo_numbers_code016]
    decide
  · exact row_decode_of_list_query directData 1000 (sortPair 16 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 16 64) 2 0 2 1 16
      masks016 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[16]!.signs[7]! = 1
    rw [holo_signs_code016]
    decide
  · exact Or.inl rfl

theorem holo_row_code016_index008 :
    HoloNaturalRow directData (16 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 16 8 1330 (sortPair 23 65) 1
  · change directData.holoMaps[16]!.pairNumbers[8]! = 1330
    rw [holo_numbers_code016]
    decide
  · exact row_decode_of_list_query directData 1330 (sortPair 23 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 23 65) 2 2 2 3 16
      masks023 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[16]!.signs[8]! = 1
    rw [holo_signs_code016]
    decide
  · exact Or.inl rfl

theorem holo_row_code016_index009 :
    HoloNaturalRow directData (16 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 16 9 1611 (sortPair 30 66) 1
  · change directData.holoMaps[16]!.pairNumbers[9]! = 1611
    rw [holo_numbers_code016]
    decide
  · exact row_decode_of_list_query directData 1611 (sortPair 30 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 30 66) 0 2 0 3 16
      masks030 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[16]!.signs[9]! = 1
    rw [holo_signs_code016]
    decide
  · exact Or.inl rfl

theorem holo_row_code016_index010 :
    HoloNaturalRow directData (16 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 16 10 1823 (sortPair 37 47) (-1)
  · change directData.holoMaps[16]!.pairNumbers[10]! = 1823
    rw [holo_numbers_code016]
    decide
  · exact row_decode_of_list_query directData 1823 (sortPair 37 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 37 47) 1 0 1 1 16
      masks037 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[16]!.signs[10]! = (-1)
    rw [holo_signs_code016]
    decide
  · exact Or.inr rfl

theorem holo_row_code016_index011 :
    HoloNaturalRow directData (16 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 16 11 1853 (sortPair 38 48) (-1)
  · change directData.holoMaps[16]!.pairNumbers[11]! = 1853
    rw [holo_numbers_code016]
    decide
  · exact row_decode_of_list_query directData 1853 (sortPair 38 48) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 38 48) 9 0 9 1 16
      masks038 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[16]!.signs[11]! = (-1)
    rw [holo_signs_code016]
    decide
  · exact Or.inr rfl

theorem holo_row_code016_index012 :
    HoloNaturalRow directData (16 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 16 12 1882 (sortPair 39 49) (-1)
  · change directData.holoMaps[16]!.pairNumbers[12]! = 1882
    rw [holo_numbers_code016]
    decide
  · exact row_decode_of_list_query directData 1882 (sortPair 39 49) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 39 49) 9 8 9 9 16
      masks039 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[16]!.signs[12]! = (-1)
    rw [holo_signs_code016]
    decide
  · exact Or.inr rfl

theorem holo_row_code016_index013 :
    HoloNaturalRow directData (16 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 16 13 1910 (sortPair 40 50) (-1)
  · change directData.holoMaps[16]!.pairNumbers[13]! = 1910
    rw [holo_numbers_code016]
    decide
  · exact row_decode_of_list_query directData 1910 (sortPair 40 50) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 40 50) 1 8 1 9 16
      masks040 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[16]!.signs[13]! = (-1)
    rw [holo_signs_code016]
    decide
  · exact Or.inr rfl

theorem holo_row_code016_index014 :
    HoloNaturalRow directData (16 : Fin 256) 14 := by
  apply holo_natural_row_of_queries directData 16 14 1937 (sortPair 41 51) (-1)
  · change directData.holoMaps[16]!.pairNumbers[14]! = 1937
    rw [holo_numbers_code016]
    decide
  · exact row_decode_of_list_query directData 1937 (sortPair 41 51) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 41 51) 5 0 5 1 16
      masks041 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[16]!.signs[14]! = (-1)
    rw [holo_signs_code016]
    decide
  · exact Or.inr rfl

theorem holo_row_code016_index015 :
    HoloNaturalRow directData (16 : Fin 256) 15 := by
  apply holo_natural_row_of_queries directData 16 15 1963 (sortPair 42 52) (-1)
  · change directData.holoMaps[16]!.pairNumbers[15]! = 1963
    rw [holo_numbers_code016]
    decide
  · exact row_decode_of_list_query directData 1963 (sortPair 42 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 42 52) 5 4 5 5 16
      masks042 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[16]!.signs[15]! = (-1)
    rw [holo_signs_code016]
    decide
  · exact Or.inr rfl

theorem holo_row_code016_index016 :
    HoloNaturalRow directData (16 : Fin 256) 16 := by
  apply holo_natural_row_of_queries directData 16 16 1988 (sortPair 43 53) (-1)
  · change directData.holoMaps[16]!.pairNumbers[16]! = 1988
    rw [holo_numbers_code016]
    decide
  · exact row_decode_of_list_query directData 1988 (sortPair 43 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 43 53) 1 4 1 5 16
      masks043 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[16]!.signs[16]! = (-1)
    rw [holo_signs_code016]
    decide
  · exact Or.inr rfl

theorem holo_row_code016_index017 :
    HoloNaturalRow directData (16 : Fin 256) 17 := by
  apply holo_natural_row_of_queries directData 16 17 2012 (sortPair 44 54) (-1)
  · change directData.holoMaps[16]!.pairNumbers[17]! = 2012
    rw [holo_numbers_code016]
    decide
  · exact row_decode_of_list_query directData 2012 (sortPair 44 54) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 44 54) 3 0 3 1 16
      masks044 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[16]!.signs[17]! = (-1)
    rw [holo_signs_code016]
    decide
  · exact Or.inr rfl

theorem holo_row_code016_index018 :
    HoloNaturalRow directData (16 : Fin 256) 18 := by
  apply holo_natural_row_of_queries directData 16 18 2035 (sortPair 45 55) (-1)
  · change directData.holoMaps[16]!.pairNumbers[18]! = 2035
    rw [holo_numbers_code016]
    decide
  · exact row_decode_of_list_query directData 2035 (sortPair 45 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 45 55) 3 2 3 3 16
      masks045 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[16]!.signs[18]! = (-1)
    rw [holo_signs_code016]
    decide
  · exact Or.inr rfl

theorem holo_row_code016_index019 :
    HoloNaturalRow directData (16 : Fin 256) 19 := by
  apply holo_natural_row_of_queries directData 16 19 2057 (sortPair 46 56) (-1)
  · change directData.holoMaps[16]!.pairNumbers[19]! = 2057
    rw [holo_numbers_code016]
    decide
  · exact row_decode_of_list_query directData 2057 (sortPair 46 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 46 56) 1 2 1 3 16
      masks046 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[16]!.signs[19]! = (-1)
    rw [holo_signs_code016]
    decide
  · exact Or.inr rfl

theorem holo_rows_code016 :
    ∀ i : Fin ((holoCoordinates directData).gram 16).dimension,
      HoloRowSound directData (16 : Fin 256) i := by
  apply holo_rows_of_natural directData 16 20 holo_dimension_code016
  intro j
  fin_cases j
  · exact holo_row_code016_index000
  · exact holo_row_code016_index001
  · exact holo_row_code016_index002
  · exact holo_row_code016_index003
  · exact holo_row_code016_index004
  · exact holo_row_code016_index005
  · exact holo_row_code016_index006
  · exact holo_row_code016_index007
  · exact holo_row_code016_index008
  · exact holo_row_code016_index009
  · exact holo_row_code016_index010
  · exact holo_row_code016_index011
  · exact holo_row_code016_index012
  · exact holo_row_code016_index013
  · exact holo_row_code016_index014
  · exact holo_row_code016_index015
  · exact holo_row_code016_index016
  · exact holo_row_code016_index017
  · exact holo_row_code016_index018
  · exact holo_row_code016_index019

end PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data
