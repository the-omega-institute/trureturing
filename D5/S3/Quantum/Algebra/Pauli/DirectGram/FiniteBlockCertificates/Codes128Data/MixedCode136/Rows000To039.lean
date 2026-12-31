/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/MixedCode136/Rows000To039
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite mixed_rows_code136 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/MixedCode136/Rows000To039.mixed_rows_code136
   digest: Exact mixed_rows_code136 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes128Data.Code136Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code136_index000 :
    MixedNaturalRow directData (136 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 136 0 2 (0,2) 1
  · change directData.mixedMaps[136]!.pairNumbers[0]! = 2
    rw [mixed_numbers_code136]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (0,2) 0 0 8 8 136
      masks000 masks002 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[136]!.signs[0]! = 1
    rw [mixed_signs_code136]
    decide
  · exact Or.inl rfl

theorem mixed_row_code136_index001 :
    MixedNaturalRow directData (136 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 136 1 274 (4,6) 1
  · change directData.mixedMaps[136]!.pairNumbers[1]! = 274
    rw [mixed_numbers_code136]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (4,6) 4 0 12 8 136
      masks004 masks006 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[136]!.signs[1]! = 1
    rw [mixed_signs_code136]
    decide
  · exact Or.inl rfl

theorem mixed_row_code136_index002 :
    MixedNaturalRow directData (136 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 136 2 546 (8,10) 1
  · change directData.mixedMaps[136]!.pairNumbers[2]! = 546
    rw [mixed_numbers_code136]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (8,10) 4 4 12 12 136
      masks008 masks010 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[136]!.signs[2]! = 1
    rw [mixed_signs_code136]
    decide
  · exact Or.inl rfl

theorem mixed_row_code136_index003 :
    MixedNaturalRow directData (136 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 136 3 818 (12,14) 1
  · change directData.mixedMaps[136]!.pairNumbers[3]! = 818
    rw [mixed_numbers_code136]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (12,14) 0 4 8 12 136
      masks012 masks014 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[136]!.signs[3]! = 1
    rw [mixed_signs_code136]
    decide
  · exact Or.inl rfl

theorem mixed_row_code136_index004 :
    MixedNaturalRow directData (136 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 136 4 1090 (16,18) 1
  · change directData.mixedMaps[136]!.pairNumbers[4]! = 1090
    rw [mixed_numbers_code136]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (16,18) 2 0 10 8 136
      masks016 masks018 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[136]!.signs[4]! = 1
    rw [mixed_signs_code136]
    decide
  · exact Or.inl rfl

theorem mixed_row_code136_index005 :
    MixedNaturalRow directData (136 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 136 5 1566 (23,25) 1
  · change directData.mixedMaps[136]!.pairNumbers[5]! = 1566
    rw [mixed_numbers_code136]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (23,25) 2 2 10 10 136
      masks023 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[136]!.signs[5]! = 1
    rw [mixed_signs_code136]
    decide
  · exact Or.inl rfl

theorem mixed_row_code136_index006 :
    MixedNaturalRow directData (136 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 136 6 2042 (30,32) 1
  · change directData.mixedMaps[136]!.pairNumbers[6]! = 2042
    rw [mixed_numbers_code136]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (30,32) 0 2 8 10 136
      masks030 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[136]!.signs[6]! = 1
    rw [mixed_signs_code136]
    decide
  · exact Or.inl rfl

theorem mixed_row_code136_index007 :
    MixedNaturalRow directData (136 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 136 7 2518 (37,39) 1
  · change directData.mixedMaps[136]!.pairNumbers[7]! = 2518
    rw [mixed_numbers_code136]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (37,39) 1 0 9 8 136
      masks037 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[136]!.signs[7]! = 1
    rw [mixed_signs_code136]
    decide
  · exact Or.inl rfl

theorem mixed_row_code136_index008 :
    MixedNaturalRow directData (136 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 136 8 3198 (47,49) 1
  · change directData.mixedMaps[136]!.pairNumbers[8]! = 3198
    rw [mixed_numbers_code136]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (47,49) 1 1 9 9 136
      masks047 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[136]!.signs[8]! = 1
    rw [mixed_signs_code136]
    decide
  · exact Or.inl rfl

theorem mixed_row_code136_index009 :
    MixedNaturalRow directData (136 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 136 9 3878 (57,59) 1
  · change directData.mixedMaps[136]!.pairNumbers[9]! = 3878
    rw [mixed_numbers_code136]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (57,59) 0 1 8 9 136
      masks057 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[136]!.signs[9]! = 1
    rw [mixed_signs_code136]
    decide
  · exact Or.inl rfl

theorem mixed_row_code136_index010 :
    MixedNaturalRow directData (136 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 136 10 134 (2,0) 1
  · change directData.mixedMaps[136]!.pairNumbers[10]! = 134
    rw [mixed_numbers_code136]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (2,0) 8 8 0 0 136
      masks002 masks000 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[136]!.signs[10]! = 1
    rw [mixed_signs_code136]
    decide
  · exact Or.inl rfl

theorem mixed_row_code136_index011 :
    MixedNaturalRow directData (136 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 136 11 406 (6,4) 1
  · change directData.mixedMaps[136]!.pairNumbers[11]! = 406
    rw [mixed_numbers_code136]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (6,4) 12 8 4 0 136
      masks006 masks004 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[136]!.signs[11]! = 1
    rw [mixed_signs_code136]
    decide
  · exact Or.inl rfl

theorem mixed_row_code136_index012 :
    MixedNaturalRow directData (136 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 136 12 678 (10,8) 1
  · change directData.mixedMaps[136]!.pairNumbers[12]! = 678
    rw [mixed_numbers_code136]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (10,8) 12 12 4 4 136
      masks010 masks008 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[136]!.signs[12]! = 1
    rw [mixed_signs_code136]
    decide
  · exact Or.inl rfl

theorem mixed_row_code136_index013 :
    MixedNaturalRow directData (136 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 136 13 950 (14,12) 1
  · change directData.mixedMaps[136]!.pairNumbers[13]! = 950
    rw [mixed_numbers_code136]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (14,12) 8 12 0 4 136
      masks014 masks012 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[136]!.signs[13]! = 1
    rw [mixed_signs_code136]
    decide
  · exact Or.inl rfl

theorem mixed_row_code136_index014 :
    MixedNaturalRow directData (136 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 136 14 1222 (18,16) 1
  · change directData.mixedMaps[136]!.pairNumbers[14]! = 1222
    rw [mixed_numbers_code136]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (18,16) 10 8 2 0 136
      masks018 masks016 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[136]!.signs[14]! = 1
    rw [mixed_signs_code136]
    decide
  · exact Or.inl rfl

theorem mixed_row_code136_index015 :
    MixedNaturalRow directData (136 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 136 15 1698 (25,23) 1
  · change directData.mixedMaps[136]!.pairNumbers[15]! = 1698
    rw [mixed_numbers_code136]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (25,23) 10 10 2 2 136
      masks025 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[136]!.signs[15]! = 1
    rw [mixed_signs_code136]
    decide
  · exact Or.inl rfl

theorem mixed_row_code136_index016 :
    MixedNaturalRow directData (136 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 136 16 2174 (32,30) 1
  · change directData.mixedMaps[136]!.pairNumbers[16]! = 2174
    rw [mixed_numbers_code136]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (32,30) 8 10 0 2 136
      masks032 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[136]!.signs[16]! = 1
    rw [mixed_signs_code136]
    decide
  · exact Or.inl rfl

theorem mixed_row_code136_index017 :
    MixedNaturalRow directData (136 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 136 17 2650 (39,37) 1
  · change directData.mixedMaps[136]!.pairNumbers[17]! = 2650
    rw [mixed_numbers_code136]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (39,37) 9 8 1 0 136
      masks039 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[136]!.signs[17]! = 1
    rw [mixed_signs_code136]
    decide
  · exact Or.inl rfl

theorem mixed_row_code136_index018 :
    MixedNaturalRow directData (136 : Fin 256) 18 := by
  apply mixed_natural_row_of_queries directData 136 18 3330 (49,47) 1
  · change directData.mixedMaps[136]!.pairNumbers[18]! = 3330
    rw [mixed_numbers_code136]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (49,47) 9 9 1 1 136
      masks049 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[136]!.signs[18]! = 1
    rw [mixed_signs_code136]
    decide
  · exact Or.inl rfl

theorem mixed_row_code136_index019 :
    MixedNaturalRow directData (136 : Fin 256) 19 := by
  apply mixed_natural_row_of_queries directData 136 19 4010 (59,57) 1
  · change directData.mixedMaps[136]!.pairNumbers[19]! = 4010
    rw [mixed_numbers_code136]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (59,57) 8 9 0 1 136
      masks059 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[136]!.signs[19]! = 1
    rw [mixed_signs_code136]
    decide
  · exact Or.inl rfl

theorem mixed_row_code136_index020 :
    MixedNaturalRow directData (136 : Fin 256) 20 := by
  apply mixed_natural_row_of_queries directData 136 20 70 (1,3) (-1)
  · change directData.mixedMaps[136]!.pairNumbers[20]! = 70
    rw [mixed_numbers_code136]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (1,3) 8 0 0 8 136
      masks001 masks003 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[136]!.signs[20]! = (-1)
    rw [mixed_signs_code136]
    decide
  · exact Or.inr rfl

theorem mixed_row_code136_index021 :
    MixedNaturalRow directData (136 : Fin 256) 21 := by
  apply mixed_natural_row_of_queries directData 136 21 342 (5,7) (-1)
  · change directData.mixedMaps[136]!.pairNumbers[21]! = 342
    rw [mixed_numbers_code136]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (5,7) 12 0 4 8 136
      masks005 masks007 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[136]!.signs[21]! = (-1)
    rw [mixed_signs_code136]
    decide
  · exact Or.inr rfl

theorem mixed_row_code136_index022 :
    MixedNaturalRow directData (136 : Fin 256) 22 := by
  apply mixed_natural_row_of_queries directData 136 22 614 (9,11) (-1)
  · change directData.mixedMaps[136]!.pairNumbers[22]! = 614
    rw [mixed_numbers_code136]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (9,11) 12 4 4 12 136
      masks009 masks011 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[136]!.signs[22]! = (-1)
    rw [mixed_signs_code136]
    decide
  · exact Or.inr rfl

theorem mixed_row_code136_index023 :
    MixedNaturalRow directData (136 : Fin 256) 23 := by
  apply mixed_natural_row_of_queries directData 136 23 886 (13,15) (-1)
  · change directData.mixedMaps[136]!.pairNumbers[23]! = 886
    rw [mixed_numbers_code136]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (13,15) 8 4 0 12 136
      masks013 masks015 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[136]!.signs[23]! = (-1)
    rw [mixed_signs_code136]
    decide
  · exact Or.inr rfl

theorem mixed_row_code136_index024 :
    MixedNaturalRow directData (136 : Fin 256) 24 := by
  apply mixed_natural_row_of_queries directData 136 24 1158 (17,19) (-1)
  · change directData.mixedMaps[136]!.pairNumbers[24]! = 1158
    rw [mixed_numbers_code136]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (17,19) 10 0 2 8 136
      masks017 masks019 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[136]!.signs[24]! = (-1)
    rw [mixed_signs_code136]
    decide
  · exact Or.inr rfl

theorem mixed_row_code136_index025 :
    MixedNaturalRow directData (136 : Fin 256) 25 := by
  apply mixed_natural_row_of_queries directData 136 25 1634 (24,26) (-1)
  · change directData.mixedMaps[136]!.pairNumbers[25]! = 1634
    rw [mixed_numbers_code136]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (24,26) 10 2 2 10 136
      masks024 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[136]!.signs[25]! = (-1)
    rw [mixed_signs_code136]
    decide
  · exact Or.inr rfl

theorem mixed_row_code136_index026 :
    MixedNaturalRow directData (136 : Fin 256) 26 := by
  apply mixed_natural_row_of_queries directData 136 26 2110 (31,33) (-1)
  · change directData.mixedMaps[136]!.pairNumbers[26]! = 2110
    rw [mixed_numbers_code136]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (31,33) 8 2 0 10 136
      masks031 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[136]!.signs[26]! = (-1)
    rw [mixed_signs_code136]
    decide
  · exact Or.inr rfl

theorem mixed_row_code136_index027 :
    MixedNaturalRow directData (136 : Fin 256) 27 := by
  apply mixed_natural_row_of_queries directData 136 27 2586 (38,40) (-1)
  · change directData.mixedMaps[136]!.pairNumbers[27]! = 2586
    rw [mixed_numbers_code136]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (38,40) 9 0 1 8 136
      masks038 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[136]!.signs[27]! = (-1)
    rw [mixed_signs_code136]
    decide
  · exact Or.inr rfl

theorem mixed_row_code136_index028 :
    MixedNaturalRow directData (136 : Fin 256) 28 := by
  apply mixed_natural_row_of_queries directData 136 28 3266 (48,50) (-1)
  · change directData.mixedMaps[136]!.pairNumbers[28]! = 3266
    rw [mixed_numbers_code136]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (48,50) 9 1 1 9 136
      masks048 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[136]!.signs[28]! = (-1)
    rw [mixed_signs_code136]
    decide
  · exact Or.inr rfl

theorem mixed_row_code136_index029 :
    MixedNaturalRow directData (136 : Fin 256) 29 := by
  apply mixed_natural_row_of_queries directData 136 29 3946 (58,60) (-1)
  · change directData.mixedMaps[136]!.pairNumbers[29]! = 3946
    rw [mixed_numbers_code136]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (58,60) 8 1 0 9 136
      masks058 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[136]!.signs[29]! = (-1)
    rw [mixed_signs_code136]
    decide
  · exact Or.inr rfl

theorem mixed_row_code136_index030 :
    MixedNaturalRow directData (136 : Fin 256) 30 := by
  apply mixed_natural_row_of_queries directData 136 30 202 (3,1) (-1)
  · change directData.mixedMaps[136]!.pairNumbers[30]! = 202
    rw [mixed_numbers_code136]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (3,1) 0 8 8 0 136
      masks003 masks001 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[136]!.signs[30]! = (-1)
    rw [mixed_signs_code136]
    decide
  · exact Or.inr rfl

theorem mixed_row_code136_index031 :
    MixedNaturalRow directData (136 : Fin 256) 31 := by
  apply mixed_natural_row_of_queries directData 136 31 474 (7,5) (-1)
  · change directData.mixedMaps[136]!.pairNumbers[31]! = 474
    rw [mixed_numbers_code136]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (7,5) 4 8 12 0 136
      masks007 masks005 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[136]!.signs[31]! = (-1)
    rw [mixed_signs_code136]
    decide
  · exact Or.inr rfl

theorem mixed_row_code136_index032 :
    MixedNaturalRow directData (136 : Fin 256) 32 := by
  apply mixed_natural_row_of_queries directData 136 32 746 (11,9) (-1)
  · change directData.mixedMaps[136]!.pairNumbers[32]! = 746
    rw [mixed_numbers_code136]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (11,9) 4 12 12 4 136
      masks011 masks009 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[136]!.signs[32]! = (-1)
    rw [mixed_signs_code136]
    decide
  · exact Or.inr rfl

theorem mixed_row_code136_index033 :
    MixedNaturalRow directData (136 : Fin 256) 33 := by
  apply mixed_natural_row_of_queries directData 136 33 1018 (15,13) (-1)
  · change directData.mixedMaps[136]!.pairNumbers[33]! = 1018
    rw [mixed_numbers_code136]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (15,13) 0 12 8 4 136
      masks015 masks013 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[136]!.signs[33]! = (-1)
    rw [mixed_signs_code136]
    decide
  · exact Or.inr rfl

theorem mixed_row_code136_index034 :
    MixedNaturalRow directData (136 : Fin 256) 34 := by
  apply mixed_natural_row_of_queries directData 136 34 1290 (19,17) (-1)
  · change directData.mixedMaps[136]!.pairNumbers[34]! = 1290
    rw [mixed_numbers_code136]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (19,17) 2 8 10 0 136
      masks019 masks017 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[136]!.signs[34]! = (-1)
    rw [mixed_signs_code136]
    decide
  · exact Or.inr rfl

theorem mixed_row_code136_index035 :
    MixedNaturalRow directData (136 : Fin 256) 35 := by
  apply mixed_natural_row_of_queries directData 136 35 1766 (26,24) (-1)
  · change directData.mixedMaps[136]!.pairNumbers[35]! = 1766
    rw [mixed_numbers_code136]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (26,24) 2 10 10 2 136
      masks026 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[136]!.signs[35]! = (-1)
    rw [mixed_signs_code136]
    decide
  · exact Or.inr rfl

theorem mixed_row_code136_index036 :
    MixedNaturalRow directData (136 : Fin 256) 36 := by
  apply mixed_natural_row_of_queries directData 136 36 2242 (33,31) (-1)
  · change directData.mixedMaps[136]!.pairNumbers[36]! = 2242
    rw [mixed_numbers_code136]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (33,31) 0 10 8 2 136
      masks033 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[136]!.signs[36]! = (-1)
    rw [mixed_signs_code136]
    decide
  · exact Or.inr rfl

theorem mixed_row_code136_index037 :
    MixedNaturalRow directData (136 : Fin 256) 37 := by
  apply mixed_natural_row_of_queries directData 136 37 2718 (40,38) (-1)
  · change directData.mixedMaps[136]!.pairNumbers[37]! = 2718
    rw [mixed_numbers_code136]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (40,38) 1 8 9 0 136
      masks040 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[136]!.signs[37]! = (-1)
    rw [mixed_signs_code136]
    decide
  · exact Or.inr rfl

theorem mixed_row_code136_index038 :
    MixedNaturalRow directData (136 : Fin 256) 38 := by
  apply mixed_natural_row_of_queries directData 136 38 3398 (50,48) (-1)
  · change directData.mixedMaps[136]!.pairNumbers[38]! = 3398
    rw [mixed_numbers_code136]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (50,48) 1 9 9 1 136
      masks050 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[136]!.signs[38]! = (-1)
    rw [mixed_signs_code136]
    decide
  · exact Or.inr rfl

theorem mixed_row_code136_index039 :
    MixedNaturalRow directData (136 : Fin 256) 39 := by
  apply mixed_natural_row_of_queries directData 136 39 4078 (60,58) (-1)
  · change directData.mixedMaps[136]!.pairNumbers[39]! = 4078
    rw [mixed_numbers_code136]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (60,58) 0 9 8 1 136
      masks060 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[136]!.signs[39]! = (-1)
    rw [mixed_signs_code136]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code136 :
    ∀ i : Fin ((mixedCoordinates directData).gram 136).dimension,
      MixedRowSound directData (136 : Fin 256) i := by
  apply mixed_rows_of_natural directData 136 40 mixed_dimension_code136
  intro j
  fin_cases j
  · exact mixed_row_code136_index000
  · exact mixed_row_code136_index001
  · exact mixed_row_code136_index002
  · exact mixed_row_code136_index003
  · exact mixed_row_code136_index004
  · exact mixed_row_code136_index005
  · exact mixed_row_code136_index006
  · exact mixed_row_code136_index007
  · exact mixed_row_code136_index008
  · exact mixed_row_code136_index009
  · exact mixed_row_code136_index010
  · exact mixed_row_code136_index011
  · exact mixed_row_code136_index012
  · exact mixed_row_code136_index013
  · exact mixed_row_code136_index014
  · exact mixed_row_code136_index015
  · exact mixed_row_code136_index016
  · exact mixed_row_code136_index017
  · exact mixed_row_code136_index018
  · exact mixed_row_code136_index019
  · exact mixed_row_code136_index020
  · exact mixed_row_code136_index021
  · exact mixed_row_code136_index022
  · exact mixed_row_code136_index023
  · exact mixed_row_code136_index024
  · exact mixed_row_code136_index025
  · exact mixed_row_code136_index026
  · exact mixed_row_code136_index027
  · exact mixed_row_code136_index028
  · exact mixed_row_code136_index029
  · exact mixed_row_code136_index030
  · exact mixed_row_code136_index031
  · exact mixed_row_code136_index032
  · exact mixed_row_code136_index033
  · exact mixed_row_code136_index034
  · exact mixed_row_code136_index035
  · exact mixed_row_code136_index036
  · exact mixed_row_code136_index037
  · exact mixed_row_code136_index038
  · exact mixed_row_code136_index039

end PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data
