/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/MixedCode128/Rows000To039
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite mixed_rows_code128 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/MixedCode128/Rows000To039.mixed_rows_code128
   digest: Exact mixed_rows_code128 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes128Data.Code128Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code128_index000 :
    MixedNaturalRow directData (128 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 128 0 3 (0,3) 1
  · change directData.mixedMaps[128]!.pairNumbers[0]! = 3
    rw [mixed_numbers_code128]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (0,3) 0 0 0 8 128
      masks000 masks003 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[128]!.signs[0]! = 1
    rw [mixed_signs_code128]
    decide
  · exact Or.inl rfl

theorem mixed_row_code128_index001 :
    MixedNaturalRow directData (128 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 128 1 275 (4,7) 1
  · change directData.mixedMaps[128]!.pairNumbers[1]! = 275
    rw [mixed_numbers_code128]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (4,7) 4 0 4 8 128
      masks004 masks007 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[128]!.signs[1]! = 1
    rw [mixed_signs_code128]
    decide
  · exact Or.inl rfl

theorem mixed_row_code128_index002 :
    MixedNaturalRow directData (128 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 128 2 547 (8,11) 1
  · change directData.mixedMaps[128]!.pairNumbers[2]! = 547
    rw [mixed_numbers_code128]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (8,11) 4 4 4 12 128
      masks008 masks011 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[128]!.signs[2]! = 1
    rw [mixed_signs_code128]
    decide
  · exact Or.inl rfl

theorem mixed_row_code128_index003 :
    MixedNaturalRow directData (128 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 128 3 819 (12,15) 1
  · change directData.mixedMaps[128]!.pairNumbers[3]! = 819
    rw [mixed_numbers_code128]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (12,15) 0 4 0 12 128
      masks012 masks015 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[128]!.signs[3]! = 1
    rw [mixed_signs_code128]
    decide
  · exact Or.inl rfl

theorem mixed_row_code128_index004 :
    MixedNaturalRow directData (128 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 128 4 1091 (16,19) 1
  · change directData.mixedMaps[128]!.pairNumbers[4]! = 1091
    rw [mixed_numbers_code128]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (16,19) 2 0 2 8 128
      masks016 masks019 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[128]!.signs[4]! = 1
    rw [mixed_signs_code128]
    decide
  · exact Or.inl rfl

theorem mixed_row_code128_index005 :
    MixedNaturalRow directData (128 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 128 5 1567 (23,26) 1
  · change directData.mixedMaps[128]!.pairNumbers[5]! = 1567
    rw [mixed_numbers_code128]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (23,26) 2 2 2 10 128
      masks023 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[128]!.signs[5]! = 1
    rw [mixed_signs_code128]
    decide
  · exact Or.inl rfl

theorem mixed_row_code128_index006 :
    MixedNaturalRow directData (128 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 128 6 2043 (30,33) 1
  · change directData.mixedMaps[128]!.pairNumbers[6]! = 2043
    rw [mixed_numbers_code128]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (30,33) 0 2 0 10 128
      masks030 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[128]!.signs[6]! = 1
    rw [mixed_signs_code128]
    decide
  · exact Or.inl rfl

theorem mixed_row_code128_index007 :
    MixedNaturalRow directData (128 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 128 7 2519 (37,40) 1
  · change directData.mixedMaps[128]!.pairNumbers[7]! = 2519
    rw [mixed_numbers_code128]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (37,40) 1 0 1 8 128
      masks037 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[128]!.signs[7]! = 1
    rw [mixed_signs_code128]
    decide
  · exact Or.inl rfl

theorem mixed_row_code128_index008 :
    MixedNaturalRow directData (128 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 128 8 3199 (47,50) 1
  · change directData.mixedMaps[128]!.pairNumbers[8]! = 3199
    rw [mixed_numbers_code128]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (47,50) 1 1 1 9 128
      masks047 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[128]!.signs[8]! = 1
    rw [mixed_signs_code128]
    decide
  · exact Or.inl rfl

theorem mixed_row_code128_index009 :
    MixedNaturalRow directData (128 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 128 9 3879 (57,60) 1
  · change directData.mixedMaps[128]!.pairNumbers[9]! = 3879
    rw [mixed_numbers_code128]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (57,60) 0 1 0 9 128
      masks057 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[128]!.signs[9]! = 1
    rw [mixed_signs_code128]
    decide
  · exact Or.inl rfl

theorem mixed_row_code128_index010 :
    MixedNaturalRow directData (128 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 128 10 201 (3,0) 1
  · change directData.mixedMaps[128]!.pairNumbers[10]! = 201
    rw [mixed_numbers_code128]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (3,0) 0 8 0 0 128
      masks003 masks000 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[128]!.signs[10]! = 1
    rw [mixed_signs_code128]
    decide
  · exact Or.inl rfl

theorem mixed_row_code128_index011 :
    MixedNaturalRow directData (128 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 128 11 473 (7,4) 1
  · change directData.mixedMaps[128]!.pairNumbers[11]! = 473
    rw [mixed_numbers_code128]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (7,4) 4 8 4 0 128
      masks007 masks004 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[128]!.signs[11]! = 1
    rw [mixed_signs_code128]
    decide
  · exact Or.inl rfl

theorem mixed_row_code128_index012 :
    MixedNaturalRow directData (128 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 128 12 745 (11,8) 1
  · change directData.mixedMaps[128]!.pairNumbers[12]! = 745
    rw [mixed_numbers_code128]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (11,8) 4 12 4 4 128
      masks011 masks008 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[128]!.signs[12]! = 1
    rw [mixed_signs_code128]
    decide
  · exact Or.inl rfl

theorem mixed_row_code128_index013 :
    MixedNaturalRow directData (128 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 128 13 1017 (15,12) 1
  · change directData.mixedMaps[128]!.pairNumbers[13]! = 1017
    rw [mixed_numbers_code128]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (15,12) 0 12 0 4 128
      masks015 masks012 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[128]!.signs[13]! = 1
    rw [mixed_signs_code128]
    decide
  · exact Or.inl rfl

theorem mixed_row_code128_index014 :
    MixedNaturalRow directData (128 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 128 14 1289 (19,16) 1
  · change directData.mixedMaps[128]!.pairNumbers[14]! = 1289
    rw [mixed_numbers_code128]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (19,16) 2 8 2 0 128
      masks019 masks016 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[128]!.signs[14]! = 1
    rw [mixed_signs_code128]
    decide
  · exact Or.inl rfl

theorem mixed_row_code128_index015 :
    MixedNaturalRow directData (128 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 128 15 1765 (26,23) 1
  · change directData.mixedMaps[128]!.pairNumbers[15]! = 1765
    rw [mixed_numbers_code128]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (26,23) 2 10 2 2 128
      masks026 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[128]!.signs[15]! = 1
    rw [mixed_signs_code128]
    decide
  · exact Or.inl rfl

theorem mixed_row_code128_index016 :
    MixedNaturalRow directData (128 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 128 16 2241 (33,30) 1
  · change directData.mixedMaps[128]!.pairNumbers[16]! = 2241
    rw [mixed_numbers_code128]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (33,30) 0 10 0 2 128
      masks033 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[128]!.signs[16]! = 1
    rw [mixed_signs_code128]
    decide
  · exact Or.inl rfl

theorem mixed_row_code128_index017 :
    MixedNaturalRow directData (128 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 128 17 2717 (40,37) 1
  · change directData.mixedMaps[128]!.pairNumbers[17]! = 2717
    rw [mixed_numbers_code128]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (40,37) 1 8 1 0 128
      masks040 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[128]!.signs[17]! = 1
    rw [mixed_signs_code128]
    decide
  · exact Or.inl rfl

theorem mixed_row_code128_index018 :
    MixedNaturalRow directData (128 : Fin 256) 18 := by
  apply mixed_natural_row_of_queries directData 128 18 3397 (50,47) 1
  · change directData.mixedMaps[128]!.pairNumbers[18]! = 3397
    rw [mixed_numbers_code128]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (50,47) 1 9 1 1 128
      masks050 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[128]!.signs[18]! = 1
    rw [mixed_signs_code128]
    decide
  · exact Or.inl rfl

theorem mixed_row_code128_index019 :
    MixedNaturalRow directData (128 : Fin 256) 19 := by
  apply mixed_natural_row_of_queries directData 128 19 4077 (60,57) 1
  · change directData.mixedMaps[128]!.pairNumbers[19]! = 4077
    rw [mixed_numbers_code128]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (60,57) 0 9 0 1 128
      masks060 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[128]!.signs[19]! = 1
    rw [mixed_signs_code128]
    decide
  · exact Or.inl rfl

theorem mixed_row_code128_index020 :
    MixedNaturalRow directData (128 : Fin 256) 20 := by
  apply mixed_natural_row_of_queries directData 128 20 135 (2,1) (-1)
  · change directData.mixedMaps[128]!.pairNumbers[20]! = 135
    rw [mixed_numbers_code128]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (2,1) 8 8 8 0 128
      masks002 masks001 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[128]!.signs[20]! = (-1)
    rw [mixed_signs_code128]
    decide
  · exact Or.inr rfl

theorem mixed_row_code128_index021 :
    MixedNaturalRow directData (128 : Fin 256) 21 := by
  apply mixed_natural_row_of_queries directData 128 21 407 (6,5) (-1)
  · change directData.mixedMaps[128]!.pairNumbers[21]! = 407
    rw [mixed_numbers_code128]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (6,5) 12 8 12 0 128
      masks006 masks005 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[128]!.signs[21]! = (-1)
    rw [mixed_signs_code128]
    decide
  · exact Or.inr rfl

theorem mixed_row_code128_index022 :
    MixedNaturalRow directData (128 : Fin 256) 22 := by
  apply mixed_natural_row_of_queries directData 128 22 679 (10,9) (-1)
  · change directData.mixedMaps[128]!.pairNumbers[22]! = 679
    rw [mixed_numbers_code128]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (10,9) 12 12 12 4 128
      masks010 masks009 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[128]!.signs[22]! = (-1)
    rw [mixed_signs_code128]
    decide
  · exact Or.inr rfl

theorem mixed_row_code128_index023 :
    MixedNaturalRow directData (128 : Fin 256) 23 := by
  apply mixed_natural_row_of_queries directData 128 23 951 (14,13) (-1)
  · change directData.mixedMaps[128]!.pairNumbers[23]! = 951
    rw [mixed_numbers_code128]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (14,13) 8 12 8 4 128
      masks014 masks013 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[128]!.signs[23]! = (-1)
    rw [mixed_signs_code128]
    decide
  · exact Or.inr rfl

theorem mixed_row_code128_index024 :
    MixedNaturalRow directData (128 : Fin 256) 24 := by
  apply mixed_natural_row_of_queries directData 128 24 1223 (18,17) (-1)
  · change directData.mixedMaps[128]!.pairNumbers[24]! = 1223
    rw [mixed_numbers_code128]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (18,17) 10 8 10 0 128
      masks018 masks017 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[128]!.signs[24]! = (-1)
    rw [mixed_signs_code128]
    decide
  · exact Or.inr rfl

theorem mixed_row_code128_index025 :
    MixedNaturalRow directData (128 : Fin 256) 25 := by
  apply mixed_natural_row_of_queries directData 128 25 1699 (25,24) (-1)
  · change directData.mixedMaps[128]!.pairNumbers[25]! = 1699
    rw [mixed_numbers_code128]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (25,24) 10 10 10 2 128
      masks025 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[128]!.signs[25]! = (-1)
    rw [mixed_signs_code128]
    decide
  · exact Or.inr rfl

theorem mixed_row_code128_index026 :
    MixedNaturalRow directData (128 : Fin 256) 26 := by
  apply mixed_natural_row_of_queries directData 128 26 2175 (32,31) (-1)
  · change directData.mixedMaps[128]!.pairNumbers[26]! = 2175
    rw [mixed_numbers_code128]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (32,31) 8 10 8 2 128
      masks032 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[128]!.signs[26]! = (-1)
    rw [mixed_signs_code128]
    decide
  · exact Or.inr rfl

theorem mixed_row_code128_index027 :
    MixedNaturalRow directData (128 : Fin 256) 27 := by
  apply mixed_natural_row_of_queries directData 128 27 2651 (39,38) (-1)
  · change directData.mixedMaps[128]!.pairNumbers[27]! = 2651
    rw [mixed_numbers_code128]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (39,38) 9 8 9 0 128
      masks039 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[128]!.signs[27]! = (-1)
    rw [mixed_signs_code128]
    decide
  · exact Or.inr rfl

theorem mixed_row_code128_index028 :
    MixedNaturalRow directData (128 : Fin 256) 28 := by
  apply mixed_natural_row_of_queries directData 128 28 3331 (49,48) (-1)
  · change directData.mixedMaps[128]!.pairNumbers[28]! = 3331
    rw [mixed_numbers_code128]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (49,48) 9 9 9 1 128
      masks049 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[128]!.signs[28]! = (-1)
    rw [mixed_signs_code128]
    decide
  · exact Or.inr rfl

theorem mixed_row_code128_index029 :
    MixedNaturalRow directData (128 : Fin 256) 29 := by
  apply mixed_natural_row_of_queries directData 128 29 4011 (59,58) (-1)
  · change directData.mixedMaps[128]!.pairNumbers[29]! = 4011
    rw [mixed_numbers_code128]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (59,58) 8 9 8 1 128
      masks059 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[128]!.signs[29]! = (-1)
    rw [mixed_signs_code128]
    decide
  · exact Or.inr rfl

theorem mixed_row_code128_index030 :
    MixedNaturalRow directData (128 : Fin 256) 30 := by
  apply mixed_natural_row_of_queries directData 128 30 69 (1,2) (-1)
  · change directData.mixedMaps[128]!.pairNumbers[30]! = 69
    rw [mixed_numbers_code128]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (1,2) 8 0 8 8 128
      masks001 masks002 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[128]!.signs[30]! = (-1)
    rw [mixed_signs_code128]
    decide
  · exact Or.inr rfl

theorem mixed_row_code128_index031 :
    MixedNaturalRow directData (128 : Fin 256) 31 := by
  apply mixed_natural_row_of_queries directData 128 31 341 (5,6) (-1)
  · change directData.mixedMaps[128]!.pairNumbers[31]! = 341
    rw [mixed_numbers_code128]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (5,6) 12 0 12 8 128
      masks005 masks006 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[128]!.signs[31]! = (-1)
    rw [mixed_signs_code128]
    decide
  · exact Or.inr rfl

theorem mixed_row_code128_index032 :
    MixedNaturalRow directData (128 : Fin 256) 32 := by
  apply mixed_natural_row_of_queries directData 128 32 613 (9,10) (-1)
  · change directData.mixedMaps[128]!.pairNumbers[32]! = 613
    rw [mixed_numbers_code128]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (9,10) 12 4 12 12 128
      masks009 masks010 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[128]!.signs[32]! = (-1)
    rw [mixed_signs_code128]
    decide
  · exact Or.inr rfl

theorem mixed_row_code128_index033 :
    MixedNaturalRow directData (128 : Fin 256) 33 := by
  apply mixed_natural_row_of_queries directData 128 33 885 (13,14) (-1)
  · change directData.mixedMaps[128]!.pairNumbers[33]! = 885
    rw [mixed_numbers_code128]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (13,14) 8 4 8 12 128
      masks013 masks014 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[128]!.signs[33]! = (-1)
    rw [mixed_signs_code128]
    decide
  · exact Or.inr rfl

theorem mixed_row_code128_index034 :
    MixedNaturalRow directData (128 : Fin 256) 34 := by
  apply mixed_natural_row_of_queries directData 128 34 1157 (17,18) (-1)
  · change directData.mixedMaps[128]!.pairNumbers[34]! = 1157
    rw [mixed_numbers_code128]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (17,18) 10 0 10 8 128
      masks017 masks018 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[128]!.signs[34]! = (-1)
    rw [mixed_signs_code128]
    decide
  · exact Or.inr rfl

theorem mixed_row_code128_index035 :
    MixedNaturalRow directData (128 : Fin 256) 35 := by
  apply mixed_natural_row_of_queries directData 128 35 1633 (24,25) (-1)
  · change directData.mixedMaps[128]!.pairNumbers[35]! = 1633
    rw [mixed_numbers_code128]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (24,25) 10 2 10 10 128
      masks024 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[128]!.signs[35]! = (-1)
    rw [mixed_signs_code128]
    decide
  · exact Or.inr rfl

theorem mixed_row_code128_index036 :
    MixedNaturalRow directData (128 : Fin 256) 36 := by
  apply mixed_natural_row_of_queries directData 128 36 2109 (31,32) (-1)
  · change directData.mixedMaps[128]!.pairNumbers[36]! = 2109
    rw [mixed_numbers_code128]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (31,32) 8 2 8 10 128
      masks031 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[128]!.signs[36]! = (-1)
    rw [mixed_signs_code128]
    decide
  · exact Or.inr rfl

theorem mixed_row_code128_index037 :
    MixedNaturalRow directData (128 : Fin 256) 37 := by
  apply mixed_natural_row_of_queries directData 128 37 2585 (38,39) (-1)
  · change directData.mixedMaps[128]!.pairNumbers[37]! = 2585
    rw [mixed_numbers_code128]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (38,39) 9 0 9 8 128
      masks038 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[128]!.signs[37]! = (-1)
    rw [mixed_signs_code128]
    decide
  · exact Or.inr rfl

theorem mixed_row_code128_index038 :
    MixedNaturalRow directData (128 : Fin 256) 38 := by
  apply mixed_natural_row_of_queries directData 128 38 3265 (48,49) (-1)
  · change directData.mixedMaps[128]!.pairNumbers[38]! = 3265
    rw [mixed_numbers_code128]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (48,49) 9 1 9 9 128
      masks048 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[128]!.signs[38]! = (-1)
    rw [mixed_signs_code128]
    decide
  · exact Or.inr rfl

theorem mixed_row_code128_index039 :
    MixedNaturalRow directData (128 : Fin 256) 39 := by
  apply mixed_natural_row_of_queries directData 128 39 3945 (58,59) (-1)
  · change directData.mixedMaps[128]!.pairNumbers[39]! = 3945
    rw [mixed_numbers_code128]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (58,59) 8 1 8 9 128
      masks058 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[128]!.signs[39]! = (-1)
    rw [mixed_signs_code128]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code128 :
    ∀ i : Fin ((mixedCoordinates directData).gram 128).dimension,
      MixedRowSound directData (128 : Fin 256) i := by
  apply mixed_rows_of_natural directData 128 40 mixed_dimension_code128
  intro j
  fin_cases j
  · exact mixed_row_code128_index000
  · exact mixed_row_code128_index001
  · exact mixed_row_code128_index002
  · exact mixed_row_code128_index003
  · exact mixed_row_code128_index004
  · exact mixed_row_code128_index005
  · exact mixed_row_code128_index006
  · exact mixed_row_code128_index007
  · exact mixed_row_code128_index008
  · exact mixed_row_code128_index009
  · exact mixed_row_code128_index010
  · exact mixed_row_code128_index011
  · exact mixed_row_code128_index012
  · exact mixed_row_code128_index013
  · exact mixed_row_code128_index014
  · exact mixed_row_code128_index015
  · exact mixed_row_code128_index016
  · exact mixed_row_code128_index017
  · exact mixed_row_code128_index018
  · exact mixed_row_code128_index019
  · exact mixed_row_code128_index020
  · exact mixed_row_code128_index021
  · exact mixed_row_code128_index022
  · exact mixed_row_code128_index023
  · exact mixed_row_code128_index024
  · exact mixed_row_code128_index025
  · exact mixed_row_code128_index026
  · exact mixed_row_code128_index027
  · exact mixed_row_code128_index028
  · exact mixed_row_code128_index029
  · exact mixed_row_code128_index030
  · exact mixed_row_code128_index031
  · exact mixed_row_code128_index032
  · exact mixed_row_code128_index033
  · exact mixed_row_code128_index034
  · exact mixed_row_code128_index035
  · exact mixed_row_code128_index036
  · exact mixed_row_code128_index037
  · exact mixed_row_code128_index038
  · exact mixed_row_code128_index039

end PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data
