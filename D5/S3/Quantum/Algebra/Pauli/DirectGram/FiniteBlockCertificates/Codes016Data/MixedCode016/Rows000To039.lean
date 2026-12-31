import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes016Data.Code016Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code016_index000 :
    MixedNaturalRow directData (16 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 16 0 57 (0,57) 1
  · rw [mixed_numbers_code016]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (0,57) 0 0 0 1 16
      masks000 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · rw [mixed_signs_code016]
    decide
  · exact Or.inl rfl

theorem mixed_row_code016_index001 :
    MixedNaturalRow directData (16 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 16 1 125 (1,58) 1
  · rw [mixed_numbers_code016]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (1,58) 8 0 8 1 16
      masks001 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · rw [mixed_signs_code016]
    decide
  · exact Or.inl rfl

theorem mixed_row_code016_index002 :
    MixedNaturalRow directData (16 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 16 2 193 (2,59) 1
  · rw [mixed_numbers_code016]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (2,59) 8 8 8 9 16
      masks002 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · rw [mixed_signs_code016]
    decide
  · exact Or.inl rfl

theorem mixed_row_code016_index003 :
    MixedNaturalRow directData (16 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 16 3 261 (3,60) 1
  · rw [mixed_numbers_code016]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (3,60) 0 8 0 9 16
      masks003 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · rw [mixed_signs_code016]
    decide
  · exact Or.inl rfl

theorem mixed_row_code016_index004 :
    MixedNaturalRow directData (16 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 16 4 329 (4,61) 1
  · rw [mixed_numbers_code016]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (4,61) 4 0 4 1 16
      masks004 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · rw [mixed_signs_code016]
    decide
  · exact Or.inl rfl

theorem mixed_row_code016_index005 :
    MixedNaturalRow directData (16 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 16 5 598 (8,62) 1
  · rw [mixed_numbers_code016]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (8,62) 4 4 4 5 16
      masks008 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · rw [mixed_signs_code016]
    decide
  · exact Or.inl rfl

theorem mixed_row_code016_index006 :
    MixedNaturalRow directData (16 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 16 6 867 (12,63) 1
  · rw [mixed_numbers_code016]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (12,63) 0 4 0 5 16
      masks012 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · rw [mixed_signs_code016]
    decide
  · exact Or.inl rfl

theorem mixed_row_code016_index007 :
    MixedNaturalRow directData (16 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 16 7 1136 (16,64) 1
  · rw [mixed_numbers_code016]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (16,64) 2 0 2 1 16
      masks016 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · rw [mixed_signs_code016]
    decide
  · exact Or.inl rfl

theorem mixed_row_code016_index008 :
    MixedNaturalRow directData (16 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 16 8 1606 (23,65) 1
  · rw [mixed_numbers_code016]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (23,65) 2 2 2 3 16
      masks023 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · rw [mixed_signs_code016]
    decide
  · exact Or.inl rfl

theorem mixed_row_code016_index009 :
    MixedNaturalRow directData (16 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 16 9 2076 (30,66) 1
  · rw [mixed_numbers_code016]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (30,66) 0 2 0 3 16
      masks030 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · rw [mixed_signs_code016]
    decide
  · exact Or.inl rfl

theorem mixed_row_code016_index010 :
    MixedNaturalRow directData (16 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 16 10 3819 (57,0) 1
  · rw [mixed_numbers_code016]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (57,0) 0 1 0 0 16
      masks057 masks000 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · rw [mixed_signs_code016]
    decide
  · exact Or.inl rfl

theorem mixed_row_code016_index011 :
    MixedNaturalRow directData (16 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 16 11 3887 (58,1) 1
  · rw [mixed_numbers_code016]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (58,1) 8 1 8 0 16
      masks058 masks001 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · rw [mixed_signs_code016]
    decide
  · exact Or.inl rfl

theorem mixed_row_code016_index012 :
    MixedNaturalRow directData (16 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 16 12 3955 (59,2) 1
  · rw [mixed_numbers_code016]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (59,2) 8 9 8 8 16
      masks059 masks002 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · rw [mixed_signs_code016]
    decide
  · exact Or.inl rfl

theorem mixed_row_code016_index013 :
    MixedNaturalRow directData (16 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 16 13 4023 (60,3) 1
  · rw [mixed_numbers_code016]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (60,3) 0 9 0 8 16
      masks060 masks003 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · rw [mixed_signs_code016]
    decide
  · exact Or.inl rfl

theorem mixed_row_code016_index014 :
    MixedNaturalRow directData (16 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 16 14 4091 (61,4) 1
  · rw [mixed_numbers_code016]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (61,4) 4 1 4 0 16
      masks061 masks004 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · rw [mixed_signs_code016]
    decide
  · exact Or.inl rfl

theorem mixed_row_code016_index015 :
    MixedNaturalRow directData (16 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 16 15 4162 (62,8) 1
  · rw [mixed_numbers_code016]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (62,8) 4 5 4 4 16
      masks062 masks008 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · rw [mixed_signs_code016]
    decide
  · exact Or.inl rfl

theorem mixed_row_code016_index016 :
    MixedNaturalRow directData (16 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 16 16 4233 (63,12) 1
  · rw [mixed_numbers_code016]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (63,12) 0 5 0 4 16
      masks063 masks012 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · rw [mixed_signs_code016]
    decide
  · exact Or.inl rfl

theorem mixed_row_code016_index017 :
    MixedNaturalRow directData (16 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 16 17 4304 (64,16) 1
  · rw [mixed_numbers_code016]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (64,16) 2 1 2 0 16
      masks064 masks016 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · rw [mixed_signs_code016]
    decide
  · exact Or.inl rfl

theorem mixed_row_code016_index018 :
    MixedNaturalRow directData (16 : Fin 256) 18 := by
  apply mixed_natural_row_of_queries directData 16 18 4378 (65,23) 1
  · rw [mixed_numbers_code016]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (65,23) 2 3 2 2 16
      masks065 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · rw [mixed_signs_code016]
    decide
  · exact Or.inl rfl

theorem mixed_row_code016_index019 :
    MixedNaturalRow directData (16 : Fin 256) 19 := by
  apply mixed_natural_row_of_queries directData 16 19 4452 (66,30) 1
  · rw [mixed_numbers_code016]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (66,30) 0 3 0 2 16
      masks066 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · rw [mixed_signs_code016]
    decide
  · exact Or.inl rfl

theorem mixed_row_code016_index020 :
    MixedNaturalRow directData (16 : Fin 256) 20 := by
  apply mixed_natural_row_of_queries directData 16 20 3186 (47,37) (-1)
  · rw [mixed_numbers_code016]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (47,37) 1 1 1 0 16
      masks047 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · rw [mixed_signs_code016]
    decide
  · exact Or.inr rfl

theorem mixed_row_code016_index021 :
    MixedNaturalRow directData (16 : Fin 256) 21 := by
  apply mixed_natural_row_of_queries directData 16 21 3254 (48,38) (-1)
  · rw [mixed_numbers_code016]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (48,38) 9 1 9 0 16
      masks048 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · rw [mixed_signs_code016]
    decide
  · exact Or.inr rfl

theorem mixed_row_code016_index022 :
    MixedNaturalRow directData (16 : Fin 256) 22 := by
  apply mixed_natural_row_of_queries directData 16 22 3322 (49,39) (-1)
  · rw [mixed_numbers_code016]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (49,39) 9 9 9 8 16
      masks049 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · rw [mixed_signs_code016]
    decide
  · exact Or.inr rfl

theorem mixed_row_code016_index023 :
    MixedNaturalRow directData (16 : Fin 256) 23 := by
  apply mixed_natural_row_of_queries directData 16 23 3390 (50,40) (-1)
  · rw [mixed_numbers_code016]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (50,40) 1 9 1 8 16
      masks050 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · rw [mixed_signs_code016]
    decide
  · exact Or.inr rfl

theorem mixed_row_code016_index024 :
    MixedNaturalRow directData (16 : Fin 256) 24 := by
  apply mixed_natural_row_of_queries directData 16 24 3458 (51,41) (-1)
  · rw [mixed_numbers_code016]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (51,41) 5 1 5 0 16
      masks051 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · rw [mixed_signs_code016]
    decide
  · exact Or.inr rfl

theorem mixed_row_code016_index025 :
    MixedNaturalRow directData (16 : Fin 256) 25 := by
  apply mixed_natural_row_of_queries directData 16 25 3526 (52,42) (-1)
  · rw [mixed_numbers_code016]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (52,42) 5 5 5 4 16
      masks052 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · rw [mixed_signs_code016]
    decide
  · exact Or.inr rfl

theorem mixed_row_code016_index026 :
    MixedNaturalRow directData (16 : Fin 256) 26 := by
  apply mixed_natural_row_of_queries directData 16 26 3594 (53,43) (-1)
  · rw [mixed_numbers_code016]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (53,43) 1 5 1 4 16
      masks053 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · rw [mixed_signs_code016]
    decide
  · exact Or.inr rfl

theorem mixed_row_code016_index027 :
    MixedNaturalRow directData (16 : Fin 256) 27 := by
  apply mixed_natural_row_of_queries directData 16 27 3662 (54,44) (-1)
  · rw [mixed_numbers_code016]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (54,44) 3 1 3 0 16
      masks054 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · rw [mixed_signs_code016]
    decide
  · exact Or.inr rfl

theorem mixed_row_code016_index028 :
    MixedNaturalRow directData (16 : Fin 256) 28 := by
  apply mixed_natural_row_of_queries directData 16 28 3730 (55,45) (-1)
  · rw [mixed_numbers_code016]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (55,45) 3 3 3 2 16
      masks055 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · rw [mixed_signs_code016]
    decide
  · exact Or.inr rfl

theorem mixed_row_code016_index029 :
    MixedNaturalRow directData (16 : Fin 256) 29 := by
  apply mixed_natural_row_of_queries directData 16 29 3798 (56,46) (-1)
  · rw [mixed_numbers_code016]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (56,46) 1 3 1 2 16
      masks056 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · rw [mixed_signs_code016]
    decide
  · exact Or.inr rfl

theorem mixed_row_code016_index030 :
    MixedNaturalRow directData (16 : Fin 256) 30 := by
  apply mixed_natural_row_of_queries directData 16 30 2526 (37,47) (-1)
  · rw [mixed_numbers_code016]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (37,47) 1 0 1 1 16
      masks037 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · rw [mixed_signs_code016]
    decide
  · exact Or.inr rfl

theorem mixed_row_code016_index031 :
    MixedNaturalRow directData (16 : Fin 256) 31 := by
  apply mixed_natural_row_of_queries directData 16 31 2594 (38,48) (-1)
  · rw [mixed_numbers_code016]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (38,48) 9 0 9 1 16
      masks038 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · rw [mixed_signs_code016]
    decide
  · exact Or.inr rfl

theorem mixed_row_code016_index032 :
    MixedNaturalRow directData (16 : Fin 256) 32 := by
  apply mixed_natural_row_of_queries directData 16 32 2662 (39,49) (-1)
  · rw [mixed_numbers_code016]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (39,49) 9 8 9 9 16
      masks039 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · rw [mixed_signs_code016]
    decide
  · exact Or.inr rfl

theorem mixed_row_code016_index033 :
    MixedNaturalRow directData (16 : Fin 256) 33 := by
  apply mixed_natural_row_of_queries directData 16 33 2730 (40,50) (-1)
  · rw [mixed_numbers_code016]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (40,50) 1 8 1 9 16
      masks040 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · rw [mixed_signs_code016]
    decide
  · exact Or.inr rfl

theorem mixed_row_code016_index034 :
    MixedNaturalRow directData (16 : Fin 256) 34 := by
  apply mixed_natural_row_of_queries directData 16 34 2798 (41,51) (-1)
  · rw [mixed_numbers_code016]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (41,51) 5 0 5 1 16
      masks041 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · rw [mixed_signs_code016]
    decide
  · exact Or.inr rfl

theorem mixed_row_code016_index035 :
    MixedNaturalRow directData (16 : Fin 256) 35 := by
  apply mixed_natural_row_of_queries directData 16 35 2866 (42,52) (-1)
  · rw [mixed_numbers_code016]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (42,52) 5 4 5 5 16
      masks042 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · rw [mixed_signs_code016]
    decide
  · exact Or.inr rfl

theorem mixed_row_code016_index036 :
    MixedNaturalRow directData (16 : Fin 256) 36 := by
  apply mixed_natural_row_of_queries directData 16 36 2934 (43,53) (-1)
  · rw [mixed_numbers_code016]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (43,53) 1 4 1 5 16
      masks043 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · rw [mixed_signs_code016]
    decide
  · exact Or.inr rfl

theorem mixed_row_code016_index037 :
    MixedNaturalRow directData (16 : Fin 256) 37 := by
  apply mixed_natural_row_of_queries directData 16 37 3002 (44,54) (-1)
  · rw [mixed_numbers_code016]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (44,54) 3 0 3 1 16
      masks044 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · rw [mixed_signs_code016]
    decide
  · exact Or.inr rfl

theorem mixed_row_code016_index038 :
    MixedNaturalRow directData (16 : Fin 256) 38 := by
  apply mixed_natural_row_of_queries directData 16 38 3070 (45,55) (-1)
  · rw [mixed_numbers_code016]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (45,55) 3 2 3 3 16
      masks045 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · rw [mixed_signs_code016]
    decide
  · exact Or.inr rfl

theorem mixed_row_code016_index039 :
    MixedNaturalRow directData (16 : Fin 256) 39 := by
  apply mixed_natural_row_of_queries directData 16 39 3138 (46,56) (-1)
  · rw [mixed_numbers_code016]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (46,56) 1 2 1 3 16
      masks046 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · rw [mixed_signs_code016]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code016 :
    ∀ i : Fin ((mixedCoordinates directData).gram 16).dimension,
      MixedRowSound directData (16 : Fin 256) i := by
  apply mixed_rows_of_natural directData 16 40 mixed_dimension_code016
  intro j
  fin_cases j
  · exact mixed_row_code016_index000
  · exact mixed_row_code016_index001
  · exact mixed_row_code016_index002
  · exact mixed_row_code016_index003
  · exact mixed_row_code016_index004
  · exact mixed_row_code016_index005
  · exact mixed_row_code016_index006
  · exact mixed_row_code016_index007
  · exact mixed_row_code016_index008
  · exact mixed_row_code016_index009
  · exact mixed_row_code016_index010
  · exact mixed_row_code016_index011
  · exact mixed_row_code016_index012
  · exact mixed_row_code016_index013
  · exact mixed_row_code016_index014
  · exact mixed_row_code016_index015
  · exact mixed_row_code016_index016
  · exact mixed_row_code016_index017
  · exact mixed_row_code016_index018
  · exact mixed_row_code016_index019
  · exact mixed_row_code016_index020
  · exact mixed_row_code016_index021
  · exact mixed_row_code016_index022
  · exact mixed_row_code016_index023
  · exact mixed_row_code016_index024
  · exact mixed_row_code016_index025
  · exact mixed_row_code016_index026
  · exact mixed_row_code016_index027
  · exact mixed_row_code016_index028
  · exact mixed_row_code016_index029
  · exact mixed_row_code016_index030
  · exact mixed_row_code016_index031
  · exact mixed_row_code016_index032
  · exact mixed_row_code016_index033
  · exact mixed_row_code016_index034
  · exact mixed_row_code016_index035
  · exact mixed_row_code016_index036
  · exact mixed_row_code016_index037
  · exact mixed_row_code016_index038
  · exact mixed_row_code016_index039

end PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data
