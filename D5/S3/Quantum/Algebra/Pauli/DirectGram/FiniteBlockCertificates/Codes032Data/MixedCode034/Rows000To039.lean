/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/MixedCode034/Rows000To039
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite mixed_rows_code034 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/MixedCode034/Rows000To039.mixed_rows_code034
   digest: Exact mixed_rows_code034 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes032Data.Code034Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code034_index000 :
    MixedNaturalRow directData (34 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 34 0 23 (0,23) 1
  · change directData.mixedMaps[34]!.pairNumbers[0]! = 23
    rw [mixed_numbers_code034]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (0,23) 0 0 2 2 34
      masks000 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[34]!.signs[0]! = 1
    rw [mixed_signs_code034]
    decide
  · exact Or.inl rfl

theorem mixed_row_code034_index001 :
    MixedNaturalRow directData (34 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 34 1 91 (1,24) 1
  · change directData.mixedMaps[34]!.pairNumbers[1]! = 91
    rw [mixed_numbers_code034]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (1,24) 8 0 10 2 34
      masks001 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[34]!.signs[1]! = 1
    rw [mixed_signs_code034]
    decide
  · exact Or.inl rfl

theorem mixed_row_code034_index002 :
    MixedNaturalRow directData (34 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 34 2 159 (2,25) 1
  · change directData.mixedMaps[34]!.pairNumbers[2]! = 159
    rw [mixed_numbers_code034]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (2,25) 8 8 10 10 34
      masks002 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[34]!.signs[2]! = 1
    rw [mixed_signs_code034]
    decide
  · exact Or.inl rfl

theorem mixed_row_code034_index003 :
    MixedNaturalRow directData (34 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 34 3 227 (3,26) 1
  · change directData.mixedMaps[34]!.pairNumbers[3]! = 227
    rw [mixed_numbers_code034]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (3,26) 0 8 2 10 34
      masks003 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[34]!.signs[3]! = 1
    rw [mixed_signs_code034]
    decide
  · exact Or.inl rfl

theorem mixed_row_code034_index004 :
    MixedNaturalRow directData (34 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 34 4 295 (4,27) 1
  · change directData.mixedMaps[34]!.pairNumbers[4]! = 295
    rw [mixed_numbers_code034]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (4,27) 4 0 6 2 34
      masks004 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[34]!.signs[4]! = 1
    rw [mixed_signs_code034]
    decide
  · exact Or.inl rfl

theorem mixed_row_code034_index005 :
    MixedNaturalRow directData (34 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 34 5 564 (8,28) 1
  · change directData.mixedMaps[34]!.pairNumbers[5]! = 564
    rw [mixed_numbers_code034]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (8,28) 4 4 6 6 34
      masks008 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[34]!.signs[5]! = 1
    rw [mixed_signs_code034]
    decide
  · exact Or.inl rfl

theorem mixed_row_code034_index006 :
    MixedNaturalRow directData (34 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 34 6 833 (12,29) 1
  · change directData.mixedMaps[34]!.pairNumbers[6]! = 833
    rw [mixed_numbers_code034]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (12,29) 0 4 2 6 34
      masks012 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[34]!.signs[6]! = 1
    rw [mixed_signs_code034]
    decide
  · exact Or.inl rfl

theorem mixed_row_code034_index007 :
    MixedNaturalRow directData (34 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 34 7 2524 (37,45) 1
  · change directData.mixedMaps[34]!.pairNumbers[7]! = 2524
    rw [mixed_numbers_code034]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (37,45) 1 0 3 2 34
      masks037 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[34]!.signs[7]! = 1
    rw [mixed_signs_code034]
    decide
  · exact Or.inl rfl

theorem mixed_row_code034_index008 :
    MixedNaturalRow directData (34 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 34 8 3204 (47,55) 1
  · change directData.mixedMaps[34]!.pairNumbers[8]! = 3204
    rw [mixed_numbers_code034]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (47,55) 1 1 3 3 34
      masks047 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[34]!.signs[8]! = 1
    rw [mixed_signs_code034]
    decide
  · exact Or.inl rfl

theorem mixed_row_code034_index009 :
    MixedNaturalRow directData (34 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 34 9 3884 (57,65) 1
  · change directData.mixedMaps[34]!.pairNumbers[9]! = 3884
    rw [mixed_numbers_code034]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (57,65) 0 1 2 3 34
      masks057 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[34]!.signs[9]! = 1
    rw [mixed_signs_code034]
    decide
  · exact Or.inl rfl

theorem mixed_row_code034_index010 :
    MixedNaturalRow directData (34 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 34 10 1541 (23,0) 1
  · change directData.mixedMaps[34]!.pairNumbers[10]! = 1541
    rw [mixed_numbers_code034]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (23,0) 2 2 0 0 34
      masks023 masks000 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[34]!.signs[10]! = 1
    rw [mixed_signs_code034]
    decide
  · exact Or.inl rfl

theorem mixed_row_code034_index011 :
    MixedNaturalRow directData (34 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 34 11 1609 (24,1) 1
  · change directData.mixedMaps[34]!.pairNumbers[11]! = 1609
    rw [mixed_numbers_code034]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (24,1) 10 2 8 0 34
      masks024 masks001 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[34]!.signs[11]! = 1
    rw [mixed_signs_code034]
    decide
  · exact Or.inl rfl

theorem mixed_row_code034_index012 :
    MixedNaturalRow directData (34 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 34 12 1677 (25,2) 1
  · change directData.mixedMaps[34]!.pairNumbers[12]! = 1677
    rw [mixed_numbers_code034]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (25,2) 10 10 8 8 34
      masks025 masks002 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[34]!.signs[12]! = 1
    rw [mixed_signs_code034]
    decide
  · exact Or.inl rfl

theorem mixed_row_code034_index013 :
    MixedNaturalRow directData (34 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 34 13 1745 (26,3) 1
  · change directData.mixedMaps[34]!.pairNumbers[13]! = 1745
    rw [mixed_numbers_code034]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (26,3) 2 10 0 8 34
      masks026 masks003 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[34]!.signs[13]! = 1
    rw [mixed_signs_code034]
    decide
  · exact Or.inl rfl

theorem mixed_row_code034_index014 :
    MixedNaturalRow directData (34 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 34 14 1813 (27,4) 1
  · change directData.mixedMaps[34]!.pairNumbers[14]! = 1813
    rw [mixed_numbers_code034]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (27,4) 6 2 4 0 34
      masks027 masks004 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[34]!.signs[14]! = 1
    rw [mixed_signs_code034]
    decide
  · exact Or.inl rfl

theorem mixed_row_code034_index015 :
    MixedNaturalRow directData (34 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 34 15 1884 (28,8) 1
  · change directData.mixedMaps[34]!.pairNumbers[15]! = 1884
    rw [mixed_numbers_code034]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (28,8) 6 6 4 4 34
      masks028 masks008 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[34]!.signs[15]! = 1
    rw [mixed_signs_code034]
    decide
  · exact Or.inl rfl

theorem mixed_row_code034_index016 :
    MixedNaturalRow directData (34 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 34 16 1955 (29,12) 1
  · change directData.mixedMaps[34]!.pairNumbers[16]! = 1955
    rw [mixed_numbers_code034]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (29,12) 2 6 0 4 34
      masks029 masks012 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[34]!.signs[16]! = 1
    rw [mixed_signs_code034]
    decide
  · exact Or.inl rfl

theorem mixed_row_code034_index017 :
    MixedNaturalRow directData (34 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 34 17 3052 (45,37) 1
  · change directData.mixedMaps[34]!.pairNumbers[17]! = 3052
    rw [mixed_numbers_code034]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (45,37) 3 2 1 0 34
      masks045 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[34]!.signs[17]! = 1
    rw [mixed_signs_code034]
    decide
  · exact Or.inl rfl

theorem mixed_row_code034_index018 :
    MixedNaturalRow directData (34 : Fin 256) 18 := by
  apply mixed_natural_row_of_queries directData 34 18 3732 (55,47) 1
  · change directData.mixedMaps[34]!.pairNumbers[18]! = 3732
    rw [mixed_numbers_code034]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (55,47) 3 3 1 1 34
      masks055 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[34]!.signs[18]! = 1
    rw [mixed_signs_code034]
    decide
  · exact Or.inl rfl

theorem mixed_row_code034_index019 :
    MixedNaturalRow directData (34 : Fin 256) 19 := by
  apply mixed_natural_row_of_queries directData 34 19 4412 (65,57) 1
  · change directData.mixedMaps[34]!.pairNumbers[19]! = 4412
    rw [mixed_numbers_code034]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (65,57) 2 3 0 1 34
      masks065 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[34]!.signs[19]! = 1
    rw [mixed_signs_code034]
    decide
  · exact Or.inl rfl

theorem mixed_row_code034_index020 :
    MixedNaturalRow directData (34 : Fin 256) 20 := by
  apply mixed_natural_row_of_queries directData 34 20 1102 (16,30) (-1)
  · change directData.mixedMaps[34]!.pairNumbers[20]! = 1102
    rw [mixed_numbers_code034]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (16,30) 2 0 0 2 34
      masks016 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[34]!.signs[20]! = (-1)
    rw [mixed_signs_code034]
    decide
  · exact Or.inr rfl

theorem mixed_row_code034_index021 :
    MixedNaturalRow directData (34 : Fin 256) 21 := by
  apply mixed_natural_row_of_queries directData 34 21 1170 (17,31) (-1)
  · change directData.mixedMaps[34]!.pairNumbers[21]! = 1170
    rw [mixed_numbers_code034]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (17,31) 10 0 8 2 34
      masks017 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[34]!.signs[21]! = (-1)
    rw [mixed_signs_code034]
    decide
  · exact Or.inr rfl

theorem mixed_row_code034_index022 :
    MixedNaturalRow directData (34 : Fin 256) 22 := by
  apply mixed_natural_row_of_queries directData 34 22 1238 (18,32) (-1)
  · change directData.mixedMaps[34]!.pairNumbers[22]! = 1238
    rw [mixed_numbers_code034]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (18,32) 10 8 8 10 34
      masks018 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[34]!.signs[22]! = (-1)
    rw [mixed_signs_code034]
    decide
  · exact Or.inr rfl

theorem mixed_row_code034_index023 :
    MixedNaturalRow directData (34 : Fin 256) 23 := by
  apply mixed_natural_row_of_queries directData 34 23 1306 (19,33) (-1)
  · change directData.mixedMaps[34]!.pairNumbers[23]! = 1306
    rw [mixed_numbers_code034]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (19,33) 2 8 0 10 34
      masks019 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[34]!.signs[23]! = (-1)
    rw [mixed_signs_code034]
    decide
  · exact Or.inr rfl

theorem mixed_row_code034_index024 :
    MixedNaturalRow directData (34 : Fin 256) 24 := by
  apply mixed_natural_row_of_queries directData 34 24 1374 (20,34) (-1)
  · change directData.mixedMaps[34]!.pairNumbers[24]! = 1374
    rw [mixed_numbers_code034]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (20,34) 6 0 4 2 34
      masks020 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[34]!.signs[24]! = (-1)
    rw [mixed_signs_code034]
    decide
  · exact Or.inr rfl

theorem mixed_row_code034_index025 :
    MixedNaturalRow directData (34 : Fin 256) 25 := by
  apply mixed_natural_row_of_queries directData 34 25 1442 (21,35) (-1)
  · change directData.mixedMaps[34]!.pairNumbers[25]! = 1442
    rw [mixed_numbers_code034]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (21,35) 6 4 4 6 34
      masks021 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[34]!.signs[25]! = (-1)
    rw [mixed_signs_code034]
    decide
  · exact Or.inr rfl

theorem mixed_row_code034_index026 :
    MixedNaturalRow directData (34 : Fin 256) 26 := by
  apply mixed_natural_row_of_queries directData 34 26 1510 (22,36) (-1)
  · change directData.mixedMaps[34]!.pairNumbers[26]! = 1510
    rw [mixed_numbers_code034]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (22,36) 2 4 0 6 34
      masks022 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[34]!.signs[26]! = (-1)
    rw [mixed_signs_code034]
    decide
  · exact Or.inr rfl

theorem mixed_row_code034_index027 :
    MixedNaturalRow directData (34 : Fin 256) 27 := by
  apply mixed_natural_row_of_queries directData 34 27 2994 (44,46) (-1)
  · change directData.mixedMaps[34]!.pairNumbers[27]! = 2994
    rw [mixed_numbers_code034]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (44,46) 3 0 1 2 34
      masks044 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[34]!.signs[27]! = (-1)
    rw [mixed_signs_code034]
    decide
  · exact Or.inr rfl

theorem mixed_row_code034_index028 :
    MixedNaturalRow directData (34 : Fin 256) 28 := by
  apply mixed_natural_row_of_queries directData 34 28 3674 (54,56) (-1)
  · change directData.mixedMaps[34]!.pairNumbers[28]! = 3674
    rw [mixed_numbers_code034]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (54,56) 3 1 1 3 34
      masks054 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[34]!.signs[28]! = (-1)
    rw [mixed_signs_code034]
    decide
  · exact Or.inr rfl

theorem mixed_row_code034_index029 :
    MixedNaturalRow directData (34 : Fin 256) 29 := by
  apply mixed_natural_row_of_queries directData 34 29 4354 (64,66) (-1)
  · change directData.mixedMaps[34]!.pairNumbers[29]! = 4354
    rw [mixed_numbers_code034]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (64,66) 2 1 0 3 34
      masks064 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[34]!.signs[29]! = (-1)
    rw [mixed_signs_code034]
    decide
  · exact Or.inr rfl

theorem mixed_row_code034_index030 :
    MixedNaturalRow directData (34 : Fin 256) 30 := by
  apply mixed_natural_row_of_queries directData 34 30 2026 (30,16) (-1)
  · change directData.mixedMaps[34]!.pairNumbers[30]! = 2026
    rw [mixed_numbers_code034]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (30,16) 0 2 2 0 34
      masks030 masks016 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[34]!.signs[30]! = (-1)
    rw [mixed_signs_code034]
    decide
  · exact Or.inr rfl

theorem mixed_row_code034_index031 :
    MixedNaturalRow directData (34 : Fin 256) 31 := by
  apply mixed_natural_row_of_queries directData 34 31 2094 (31,17) (-1)
  · change directData.mixedMaps[34]!.pairNumbers[31]! = 2094
    rw [mixed_numbers_code034]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (31,17) 8 2 10 0 34
      masks031 masks017 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[34]!.signs[31]! = (-1)
    rw [mixed_signs_code034]
    decide
  · exact Or.inr rfl

theorem mixed_row_code034_index032 :
    MixedNaturalRow directData (34 : Fin 256) 32 := by
  apply mixed_natural_row_of_queries directData 34 32 2162 (32,18) (-1)
  · change directData.mixedMaps[34]!.pairNumbers[32]! = 2162
    rw [mixed_numbers_code034]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (32,18) 8 10 10 8 34
      masks032 masks018 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[34]!.signs[32]! = (-1)
    rw [mixed_signs_code034]
    decide
  · exact Or.inr rfl

theorem mixed_row_code034_index033 :
    MixedNaturalRow directData (34 : Fin 256) 33 := by
  apply mixed_natural_row_of_queries directData 34 33 2230 (33,19) (-1)
  · change directData.mixedMaps[34]!.pairNumbers[33]! = 2230
    rw [mixed_numbers_code034]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (33,19) 0 10 2 8 34
      masks033 masks019 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[34]!.signs[33]! = (-1)
    rw [mixed_signs_code034]
    decide
  · exact Or.inr rfl

theorem mixed_row_code034_index034 :
    MixedNaturalRow directData (34 : Fin 256) 34 := by
  apply mixed_natural_row_of_queries directData 34 34 2298 (34,20) (-1)
  · change directData.mixedMaps[34]!.pairNumbers[34]! = 2298
    rw [mixed_numbers_code034]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (34,20) 4 2 6 0 34
      masks034 masks020 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[34]!.signs[34]! = (-1)
    rw [mixed_signs_code034]
    decide
  · exact Or.inr rfl

theorem mixed_row_code034_index035 :
    MixedNaturalRow directData (34 : Fin 256) 35 := by
  apply mixed_natural_row_of_queries directData 34 35 2366 (35,21) (-1)
  · change directData.mixedMaps[34]!.pairNumbers[35]! = 2366
    rw [mixed_numbers_code034]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (35,21) 4 6 6 4 34
      masks035 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[34]!.signs[35]! = (-1)
    rw [mixed_signs_code034]
    decide
  · exact Or.inr rfl

theorem mixed_row_code034_index036 :
    MixedNaturalRow directData (34 : Fin 256) 36 := by
  apply mixed_natural_row_of_queries directData 34 36 2434 (36,22) (-1)
  · change directData.mixedMaps[34]!.pairNumbers[36]! = 2434
    rw [mixed_numbers_code034]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (36,22) 0 6 2 4 34
      masks036 masks022 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[34]!.signs[36]! = (-1)
    rw [mixed_signs_code034]
    decide
  · exact Or.inr rfl

theorem mixed_row_code034_index037 :
    MixedNaturalRow directData (34 : Fin 256) 37 := by
  apply mixed_natural_row_of_queries directData 34 37 3126 (46,44) (-1)
  · change directData.mixedMaps[34]!.pairNumbers[37]! = 3126
    rw [mixed_numbers_code034]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (46,44) 1 2 3 0 34
      masks046 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[34]!.signs[37]! = (-1)
    rw [mixed_signs_code034]
    decide
  · exact Or.inr rfl

theorem mixed_row_code034_index038 :
    MixedNaturalRow directData (34 : Fin 256) 38 := by
  apply mixed_natural_row_of_queries directData 34 38 3806 (56,54) (-1)
  · change directData.mixedMaps[34]!.pairNumbers[38]! = 3806
    rw [mixed_numbers_code034]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (56,54) 1 3 3 1 34
      masks056 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[34]!.signs[38]! = (-1)
    rw [mixed_signs_code034]
    decide
  · exact Or.inr rfl

theorem mixed_row_code034_index039 :
    MixedNaturalRow directData (34 : Fin 256) 39 := by
  apply mixed_natural_row_of_queries directData 34 39 4486 (66,64) (-1)
  · change directData.mixedMaps[34]!.pairNumbers[39]! = 4486
    rw [mixed_numbers_code034]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (66,64) 0 3 2 1 34
      masks066 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[34]!.signs[39]! = (-1)
    rw [mixed_signs_code034]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code034 :
    ∀ i : Fin ((mixedCoordinates directData).gram 34).dimension,
      MixedRowSound directData (34 : Fin 256) i := by
  apply mixed_rows_of_natural directData 34 40 mixed_dimension_code034
  intro j
  fin_cases j
  · exact mixed_row_code034_index000
  · exact mixed_row_code034_index001
  · exact mixed_row_code034_index002
  · exact mixed_row_code034_index003
  · exact mixed_row_code034_index004
  · exact mixed_row_code034_index005
  · exact mixed_row_code034_index006
  · exact mixed_row_code034_index007
  · exact mixed_row_code034_index008
  · exact mixed_row_code034_index009
  · exact mixed_row_code034_index010
  · exact mixed_row_code034_index011
  · exact mixed_row_code034_index012
  · exact mixed_row_code034_index013
  · exact mixed_row_code034_index014
  · exact mixed_row_code034_index015
  · exact mixed_row_code034_index016
  · exact mixed_row_code034_index017
  · exact mixed_row_code034_index018
  · exact mixed_row_code034_index019
  · exact mixed_row_code034_index020
  · exact mixed_row_code034_index021
  · exact mixed_row_code034_index022
  · exact mixed_row_code034_index023
  · exact mixed_row_code034_index024
  · exact mixed_row_code034_index025
  · exact mixed_row_code034_index026
  · exact mixed_row_code034_index027
  · exact mixed_row_code034_index028
  · exact mixed_row_code034_index029
  · exact mixed_row_code034_index030
  · exact mixed_row_code034_index031
  · exact mixed_row_code034_index032
  · exact mixed_row_code034_index033
  · exact mixed_row_code034_index034
  · exact mixed_row_code034_index035
  · exact mixed_row_code034_index036
  · exact mixed_row_code034_index037
  · exact mixed_row_code034_index038
  · exact mixed_row_code034_index039

end PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data
