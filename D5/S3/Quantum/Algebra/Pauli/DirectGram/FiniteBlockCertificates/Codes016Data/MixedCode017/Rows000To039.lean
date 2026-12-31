/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/MixedCode017/Rows000To039
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite mixed_rows_code017 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/MixedCode017/Rows000To039.mixed_rows_code017
   digest: Exact mixed_rows_code017 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes016Data.Code017Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code017_index000 :
    MixedNaturalRow directData (17 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 17 0 47 (0,47) 1
  · change directData.mixedMaps[17]!.pairNumbers[0]! = 47
    rw [mixed_numbers_code017]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (0,47) 0 0 1 1 17
      masks000 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[17]!.signs[0]! = 1
    rw [mixed_signs_code017]
    decide
  · exact Or.inl rfl

theorem mixed_row_code017_index001 :
    MixedNaturalRow directData (17 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 17 1 115 (1,48) 1
  · change directData.mixedMaps[17]!.pairNumbers[1]! = 115
    rw [mixed_numbers_code017]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (1,48) 8 0 9 1 17
      masks001 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[17]!.signs[1]! = 1
    rw [mixed_signs_code017]
    decide
  · exact Or.inl rfl

theorem mixed_row_code017_index002 :
    MixedNaturalRow directData (17 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 17 2 183 (2,49) 1
  · change directData.mixedMaps[17]!.pairNumbers[2]! = 183
    rw [mixed_numbers_code017]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (2,49) 8 8 9 9 17
      masks002 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[17]!.signs[2]! = 1
    rw [mixed_signs_code017]
    decide
  · exact Or.inl rfl

theorem mixed_row_code017_index003 :
    MixedNaturalRow directData (17 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 17 3 251 (3,50) 1
  · change directData.mixedMaps[17]!.pairNumbers[3]! = 251
    rw [mixed_numbers_code017]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (3,50) 0 8 1 9 17
      masks003 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[17]!.signs[3]! = 1
    rw [mixed_signs_code017]
    decide
  · exact Or.inl rfl

theorem mixed_row_code017_index004 :
    MixedNaturalRow directData (17 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 17 4 319 (4,51) 1
  · change directData.mixedMaps[17]!.pairNumbers[4]! = 319
    rw [mixed_numbers_code017]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (4,51) 4 0 5 1 17
      masks004 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[17]!.signs[4]! = 1
    rw [mixed_signs_code017]
    decide
  · exact Or.inl rfl

theorem mixed_row_code017_index005 :
    MixedNaturalRow directData (17 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 17 5 588 (8,52) 1
  · change directData.mixedMaps[17]!.pairNumbers[5]! = 588
    rw [mixed_numbers_code017]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (8,52) 4 4 5 5 17
      masks008 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[17]!.signs[5]! = 1
    rw [mixed_signs_code017]
    decide
  · exact Or.inl rfl

theorem mixed_row_code017_index006 :
    MixedNaturalRow directData (17 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 17 6 857 (12,53) 1
  · change directData.mixedMaps[17]!.pairNumbers[6]! = 857
    rw [mixed_numbers_code017]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (12,53) 0 4 1 5 17
      masks012 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[17]!.signs[6]! = 1
    rw [mixed_signs_code017]
    decide
  · exact Or.inl rfl

theorem mixed_row_code017_index007 :
    MixedNaturalRow directData (17 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 17 7 1126 (16,54) 1
  · change directData.mixedMaps[17]!.pairNumbers[7]! = 1126
    rw [mixed_numbers_code017]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (16,54) 2 0 3 1 17
      masks016 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[17]!.signs[7]! = 1
    rw [mixed_signs_code017]
    decide
  · exact Or.inl rfl

theorem mixed_row_code017_index008 :
    MixedNaturalRow directData (17 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 17 8 1596 (23,55) 1
  · change directData.mixedMaps[17]!.pairNumbers[8]! = 1596
    rw [mixed_numbers_code017]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (23,55) 2 2 3 3 17
      masks023 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[17]!.signs[8]! = 1
    rw [mixed_signs_code017]
    decide
  · exact Or.inl rfl

theorem mixed_row_code017_index009 :
    MixedNaturalRow directData (17 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 17 9 2066 (30,56) 1
  · change directData.mixedMaps[17]!.pairNumbers[9]! = 2066
    rw [mixed_numbers_code017]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (30,56) 0 2 1 3 17
      masks030 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[17]!.signs[9]! = 1
    rw [mixed_signs_code017]
    decide
  · exact Or.inl rfl

theorem mixed_row_code017_index010 :
    MixedNaturalRow directData (17 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 17 10 3149 (47,0) 1
  · change directData.mixedMaps[17]!.pairNumbers[10]! = 3149
    rw [mixed_numbers_code017]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (47,0) 1 1 0 0 17
      masks047 masks000 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[17]!.signs[10]! = 1
    rw [mixed_signs_code017]
    decide
  · exact Or.inl rfl

theorem mixed_row_code017_index011 :
    MixedNaturalRow directData (17 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 17 11 3217 (48,1) 1
  · change directData.mixedMaps[17]!.pairNumbers[11]! = 3217
    rw [mixed_numbers_code017]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (48,1) 9 1 8 0 17
      masks048 masks001 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[17]!.signs[11]! = 1
    rw [mixed_signs_code017]
    decide
  · exact Or.inl rfl

theorem mixed_row_code017_index012 :
    MixedNaturalRow directData (17 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 17 12 3285 (49,2) 1
  · change directData.mixedMaps[17]!.pairNumbers[12]! = 3285
    rw [mixed_numbers_code017]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (49,2) 9 9 8 8 17
      masks049 masks002 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[17]!.signs[12]! = 1
    rw [mixed_signs_code017]
    decide
  · exact Or.inl rfl

theorem mixed_row_code017_index013 :
    MixedNaturalRow directData (17 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 17 13 3353 (50,3) 1
  · change directData.mixedMaps[17]!.pairNumbers[13]! = 3353
    rw [mixed_numbers_code017]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (50,3) 1 9 0 8 17
      masks050 masks003 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[17]!.signs[13]! = 1
    rw [mixed_signs_code017]
    decide
  · exact Or.inl rfl

theorem mixed_row_code017_index014 :
    MixedNaturalRow directData (17 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 17 14 3421 (51,4) 1
  · change directData.mixedMaps[17]!.pairNumbers[14]! = 3421
    rw [mixed_numbers_code017]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (51,4) 5 1 4 0 17
      masks051 masks004 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[17]!.signs[14]! = 1
    rw [mixed_signs_code017]
    decide
  · exact Or.inl rfl

theorem mixed_row_code017_index015 :
    MixedNaturalRow directData (17 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 17 15 3492 (52,8) 1
  · change directData.mixedMaps[17]!.pairNumbers[15]! = 3492
    rw [mixed_numbers_code017]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (52,8) 5 5 4 4 17
      masks052 masks008 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[17]!.signs[15]! = 1
    rw [mixed_signs_code017]
    decide
  · exact Or.inl rfl

theorem mixed_row_code017_index016 :
    MixedNaturalRow directData (17 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 17 16 3563 (53,12) 1
  · change directData.mixedMaps[17]!.pairNumbers[16]! = 3563
    rw [mixed_numbers_code017]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (53,12) 1 5 0 4 17
      masks053 masks012 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[17]!.signs[16]! = 1
    rw [mixed_signs_code017]
    decide
  · exact Or.inl rfl

theorem mixed_row_code017_index017 :
    MixedNaturalRow directData (17 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 17 17 3634 (54,16) 1
  · change directData.mixedMaps[17]!.pairNumbers[17]! = 3634
    rw [mixed_numbers_code017]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (54,16) 3 1 2 0 17
      masks054 masks016 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[17]!.signs[17]! = 1
    rw [mixed_signs_code017]
    decide
  · exact Or.inl rfl

theorem mixed_row_code017_index018 :
    MixedNaturalRow directData (17 : Fin 256) 18 := by
  apply mixed_natural_row_of_queries directData 17 18 3708 (55,23) 1
  · change directData.mixedMaps[17]!.pairNumbers[18]! = 3708
    rw [mixed_numbers_code017]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (55,23) 3 3 2 2 17
      masks055 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[17]!.signs[18]! = 1
    rw [mixed_signs_code017]
    decide
  · exact Or.inl rfl

theorem mixed_row_code017_index019 :
    MixedNaturalRow directData (17 : Fin 256) 19 := by
  apply mixed_natural_row_of_queries directData 17 19 3782 (56,30) 1
  · change directData.mixedMaps[17]!.pairNumbers[19]! = 3782
    rw [mixed_numbers_code017]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (56,30) 1 3 0 2 17
      masks056 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[17]!.signs[19]! = 1
    rw [mixed_signs_code017]
    decide
  · exact Or.inl rfl

theorem mixed_row_code017_index020 :
    MixedNaturalRow directData (17 : Fin 256) 20 := by
  apply mixed_natural_row_of_queries directData 17 20 2536 (37,57) (-1)
  · change directData.mixedMaps[17]!.pairNumbers[20]! = 2536
    rw [mixed_numbers_code017]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (37,57) 1 0 0 1 17
      masks037 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[17]!.signs[20]! = (-1)
    rw [mixed_signs_code017]
    decide
  · exact Or.inr rfl

theorem mixed_row_code017_index021 :
    MixedNaturalRow directData (17 : Fin 256) 21 := by
  apply mixed_natural_row_of_queries directData 17 21 2604 (38,58) (-1)
  · change directData.mixedMaps[17]!.pairNumbers[21]! = 2604
    rw [mixed_numbers_code017]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (38,58) 9 0 8 1 17
      masks038 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[17]!.signs[21]! = (-1)
    rw [mixed_signs_code017]
    decide
  · exact Or.inr rfl

theorem mixed_row_code017_index022 :
    MixedNaturalRow directData (17 : Fin 256) 22 := by
  apply mixed_natural_row_of_queries directData 17 22 2672 (39,59) (-1)
  · change directData.mixedMaps[17]!.pairNumbers[22]! = 2672
    rw [mixed_numbers_code017]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (39,59) 9 8 8 9 17
      masks039 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[17]!.signs[22]! = (-1)
    rw [mixed_signs_code017]
    decide
  · exact Or.inr rfl

theorem mixed_row_code017_index023 :
    MixedNaturalRow directData (17 : Fin 256) 23 := by
  apply mixed_natural_row_of_queries directData 17 23 2740 (40,60) (-1)
  · change directData.mixedMaps[17]!.pairNumbers[23]! = 2740
    rw [mixed_numbers_code017]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (40,60) 1 8 0 9 17
      masks040 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[17]!.signs[23]! = (-1)
    rw [mixed_signs_code017]
    decide
  · exact Or.inr rfl

theorem mixed_row_code017_index024 :
    MixedNaturalRow directData (17 : Fin 256) 24 := by
  apply mixed_natural_row_of_queries directData 17 24 2808 (41,61) (-1)
  · change directData.mixedMaps[17]!.pairNumbers[24]! = 2808
    rw [mixed_numbers_code017]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (41,61) 5 0 4 1 17
      masks041 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[17]!.signs[24]! = (-1)
    rw [mixed_signs_code017]
    decide
  · exact Or.inr rfl

theorem mixed_row_code017_index025 :
    MixedNaturalRow directData (17 : Fin 256) 25 := by
  apply mixed_natural_row_of_queries directData 17 25 2876 (42,62) (-1)
  · change directData.mixedMaps[17]!.pairNumbers[25]! = 2876
    rw [mixed_numbers_code017]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (42,62) 5 4 4 5 17
      masks042 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[17]!.signs[25]! = (-1)
    rw [mixed_signs_code017]
    decide
  · exact Or.inr rfl

theorem mixed_row_code017_index026 :
    MixedNaturalRow directData (17 : Fin 256) 26 := by
  apply mixed_natural_row_of_queries directData 17 26 2944 (43,63) (-1)
  · change directData.mixedMaps[17]!.pairNumbers[26]! = 2944
    rw [mixed_numbers_code017]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (43,63) 1 4 0 5 17
      masks043 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[17]!.signs[26]! = (-1)
    rw [mixed_signs_code017]
    decide
  · exact Or.inr rfl

theorem mixed_row_code017_index027 :
    MixedNaturalRow directData (17 : Fin 256) 27 := by
  apply mixed_natural_row_of_queries directData 17 27 3012 (44,64) (-1)
  · change directData.mixedMaps[17]!.pairNumbers[27]! = 3012
    rw [mixed_numbers_code017]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (44,64) 3 0 2 1 17
      masks044 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[17]!.signs[27]! = (-1)
    rw [mixed_signs_code017]
    decide
  · exact Or.inr rfl

theorem mixed_row_code017_index028 :
    MixedNaturalRow directData (17 : Fin 256) 28 := by
  apply mixed_natural_row_of_queries directData 17 28 3080 (45,65) (-1)
  · change directData.mixedMaps[17]!.pairNumbers[28]! = 3080
    rw [mixed_numbers_code017]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (45,65) 3 2 2 3 17
      masks045 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[17]!.signs[28]! = (-1)
    rw [mixed_signs_code017]
    decide
  · exact Or.inr rfl

theorem mixed_row_code017_index029 :
    MixedNaturalRow directData (17 : Fin 256) 29 := by
  apply mixed_natural_row_of_queries directData 17 29 3148 (46,66) (-1)
  · change directData.mixedMaps[17]!.pairNumbers[29]! = 3148
    rw [mixed_numbers_code017]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (46,66) 1 2 0 3 17
      masks046 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[17]!.signs[29]! = (-1)
    rw [mixed_signs_code017]
    decide
  · exact Or.inr rfl

theorem mixed_row_code017_index030 :
    MixedNaturalRow directData (17 : Fin 256) 30 := by
  apply mixed_natural_row_of_queries directData 17 30 3856 (57,37) (-1)
  · change directData.mixedMaps[17]!.pairNumbers[30]! = 3856
    rw [mixed_numbers_code017]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (57,37) 0 1 1 0 17
      masks057 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[17]!.signs[30]! = (-1)
    rw [mixed_signs_code017]
    decide
  · exact Or.inr rfl

theorem mixed_row_code017_index031 :
    MixedNaturalRow directData (17 : Fin 256) 31 := by
  apply mixed_natural_row_of_queries directData 17 31 3924 (58,38) (-1)
  · change directData.mixedMaps[17]!.pairNumbers[31]! = 3924
    rw [mixed_numbers_code017]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (58,38) 8 1 9 0 17
      masks058 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[17]!.signs[31]! = (-1)
    rw [mixed_signs_code017]
    decide
  · exact Or.inr rfl

theorem mixed_row_code017_index032 :
    MixedNaturalRow directData (17 : Fin 256) 32 := by
  apply mixed_natural_row_of_queries directData 17 32 3992 (59,39) (-1)
  · change directData.mixedMaps[17]!.pairNumbers[32]! = 3992
    rw [mixed_numbers_code017]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (59,39) 8 9 9 8 17
      masks059 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[17]!.signs[32]! = (-1)
    rw [mixed_signs_code017]
    decide
  · exact Or.inr rfl

theorem mixed_row_code017_index033 :
    MixedNaturalRow directData (17 : Fin 256) 33 := by
  apply mixed_natural_row_of_queries directData 17 33 4060 (60,40) (-1)
  · change directData.mixedMaps[17]!.pairNumbers[33]! = 4060
    rw [mixed_numbers_code017]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (60,40) 0 9 1 8 17
      masks060 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[17]!.signs[33]! = (-1)
    rw [mixed_signs_code017]
    decide
  · exact Or.inr rfl

theorem mixed_row_code017_index034 :
    MixedNaturalRow directData (17 : Fin 256) 34 := by
  apply mixed_natural_row_of_queries directData 17 34 4128 (61,41) (-1)
  · change directData.mixedMaps[17]!.pairNumbers[34]! = 4128
    rw [mixed_numbers_code017]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (61,41) 4 1 5 0 17
      masks061 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[17]!.signs[34]! = (-1)
    rw [mixed_signs_code017]
    decide
  · exact Or.inr rfl

theorem mixed_row_code017_index035 :
    MixedNaturalRow directData (17 : Fin 256) 35 := by
  apply mixed_natural_row_of_queries directData 17 35 4196 (62,42) (-1)
  · change directData.mixedMaps[17]!.pairNumbers[35]! = 4196
    rw [mixed_numbers_code017]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (62,42) 4 5 5 4 17
      masks062 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[17]!.signs[35]! = (-1)
    rw [mixed_signs_code017]
    decide
  · exact Or.inr rfl

theorem mixed_row_code017_index036 :
    MixedNaturalRow directData (17 : Fin 256) 36 := by
  apply mixed_natural_row_of_queries directData 17 36 4264 (63,43) (-1)
  · change directData.mixedMaps[17]!.pairNumbers[36]! = 4264
    rw [mixed_numbers_code017]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (63,43) 0 5 1 4 17
      masks063 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[17]!.signs[36]! = (-1)
    rw [mixed_signs_code017]
    decide
  · exact Or.inr rfl

theorem mixed_row_code017_index037 :
    MixedNaturalRow directData (17 : Fin 256) 37 := by
  apply mixed_natural_row_of_queries directData 17 37 4332 (64,44) (-1)
  · change directData.mixedMaps[17]!.pairNumbers[37]! = 4332
    rw [mixed_numbers_code017]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (64,44) 2 1 3 0 17
      masks064 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[17]!.signs[37]! = (-1)
    rw [mixed_signs_code017]
    decide
  · exact Or.inr rfl

theorem mixed_row_code017_index038 :
    MixedNaturalRow directData (17 : Fin 256) 38 := by
  apply mixed_natural_row_of_queries directData 17 38 4400 (65,45) (-1)
  · change directData.mixedMaps[17]!.pairNumbers[38]! = 4400
    rw [mixed_numbers_code017]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (65,45) 2 3 3 2 17
      masks065 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[17]!.signs[38]! = (-1)
    rw [mixed_signs_code017]
    decide
  · exact Or.inr rfl

theorem mixed_row_code017_index039 :
    MixedNaturalRow directData (17 : Fin 256) 39 := by
  apply mixed_natural_row_of_queries directData 17 39 4468 (66,46) (-1)
  · change directData.mixedMaps[17]!.pairNumbers[39]! = 4468
    rw [mixed_numbers_code017]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (66,46) 0 3 1 2 17
      masks066 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[17]!.signs[39]! = (-1)
    rw [mixed_signs_code017]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code017 :
    ∀ i : Fin ((mixedCoordinates directData).gram 17).dimension,
      MixedRowSound directData (17 : Fin 256) i := by
  apply mixed_rows_of_natural directData 17 40 mixed_dimension_code017
  intro j
  fin_cases j
  · exact mixed_row_code017_index000
  · exact mixed_row_code017_index001
  · exact mixed_row_code017_index002
  · exact mixed_row_code017_index003
  · exact mixed_row_code017_index004
  · exact mixed_row_code017_index005
  · exact mixed_row_code017_index006
  · exact mixed_row_code017_index007
  · exact mixed_row_code017_index008
  · exact mixed_row_code017_index009
  · exact mixed_row_code017_index010
  · exact mixed_row_code017_index011
  · exact mixed_row_code017_index012
  · exact mixed_row_code017_index013
  · exact mixed_row_code017_index014
  · exact mixed_row_code017_index015
  · exact mixed_row_code017_index016
  · exact mixed_row_code017_index017
  · exact mixed_row_code017_index018
  · exact mixed_row_code017_index019
  · exact mixed_row_code017_index020
  · exact mixed_row_code017_index021
  · exact mixed_row_code017_index022
  · exact mixed_row_code017_index023
  · exact mixed_row_code017_index024
  · exact mixed_row_code017_index025
  · exact mixed_row_code017_index026
  · exact mixed_row_code017_index027
  · exact mixed_row_code017_index028
  · exact mixed_row_code017_index029
  · exact mixed_row_code017_index030
  · exact mixed_row_code017_index031
  · exact mixed_row_code017_index032
  · exact mixed_row_code017_index033
  · exact mixed_row_code017_index034
  · exact mixed_row_code017_index035
  · exact mixed_row_code017_index036
  · exact mixed_row_code017_index037
  · exact mixed_row_code017_index038
  · exact mixed_row_code017_index039

end PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data
