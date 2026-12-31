/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/MixedCode068/Rows000To039
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite mixed_rows_code068 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/MixedCode068/Rows000To039.mixed_rows_code068
   digest: Exact mixed_rows_code068 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes064Data.Code068Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code068_index000 :
    MixedNaturalRow directData (68 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 68 0 8 (0,8) 1
  · change directData.mixedMaps[68]!.pairNumbers[0]! = 8
    rw [mixed_numbers_code068]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (0,8) 0 0 4 4 68
      masks000 masks008 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[68]!.signs[0]! = 1
    rw [mixed_signs_code068]
    decide
  · exact Or.inl rfl

theorem mixed_row_code068_index001 :
    MixedNaturalRow directData (68 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 68 1 76 (1,9) 1
  · change directData.mixedMaps[68]!.pairNumbers[1]! = 76
    rw [mixed_numbers_code068]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (1,9) 8 0 12 4 68
      masks001 masks009 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[68]!.signs[1]! = 1
    rw [mixed_signs_code068]
    decide
  · exact Or.inl rfl

theorem mixed_row_code068_index002 :
    MixedNaturalRow directData (68 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 68 2 144 (2,10) 1
  · change directData.mixedMaps[68]!.pairNumbers[2]! = 144
    rw [mixed_numbers_code068]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (2,10) 8 8 12 12 68
      masks002 masks010 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[68]!.signs[2]! = 1
    rw [mixed_signs_code068]
    decide
  · exact Or.inl rfl

theorem mixed_row_code068_index003 :
    MixedNaturalRow directData (68 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 68 3 212 (3,11) 1
  · change directData.mixedMaps[68]!.pairNumbers[3]! = 212
    rw [mixed_numbers_code068]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (3,11) 0 8 4 12 68
      masks003 masks011 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[68]!.signs[3]! = 1
    rw [mixed_signs_code068]
    decide
  · exact Or.inl rfl

theorem mixed_row_code068_index004 :
    MixedNaturalRow directData (68 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 68 4 1093 (16,21) 1
  · change directData.mixedMaps[68]!.pairNumbers[4]! = 1093
    rw [mixed_numbers_code068]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (16,21) 2 0 6 4 68
      masks016 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[68]!.signs[4]! = 1
    rw [mixed_signs_code068]
    decide
  · exact Or.inl rfl

theorem mixed_row_code068_index005 :
    MixedNaturalRow directData (68 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 68 5 1569 (23,28) 1
  · change directData.mixedMaps[68]!.pairNumbers[5]! = 1569
    rw [mixed_numbers_code068]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (23,28) 2 2 6 6 68
      masks023 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[68]!.signs[5]! = 1
    rw [mixed_signs_code068]
    decide
  · exact Or.inl rfl

theorem mixed_row_code068_index006 :
    MixedNaturalRow directData (68 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 68 6 2045 (30,35) 1
  · change directData.mixedMaps[68]!.pairNumbers[6]! = 2045
    rw [mixed_numbers_code068]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (30,35) 0 2 4 6 68
      masks030 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[68]!.signs[6]! = 1
    rw [mixed_signs_code068]
    decide
  · exact Or.inl rfl

theorem mixed_row_code068_index007 :
    MixedNaturalRow directData (68 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 68 7 2521 (37,42) 1
  · change directData.mixedMaps[68]!.pairNumbers[7]! = 2521
    rw [mixed_numbers_code068]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (37,42) 1 0 5 4 68
      masks037 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[68]!.signs[7]! = 1
    rw [mixed_signs_code068]
    decide
  · exact Or.inl rfl

theorem mixed_row_code068_index008 :
    MixedNaturalRow directData (68 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 68 8 3201 (47,52) 1
  · change directData.mixedMaps[68]!.pairNumbers[8]! = 3201
    rw [mixed_numbers_code068]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (47,52) 1 1 5 5 68
      masks047 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[68]!.signs[8]! = 1
    rw [mixed_signs_code068]
    decide
  · exact Or.inl rfl

theorem mixed_row_code068_index009 :
    MixedNaturalRow directData (68 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 68 9 3881 (57,62) 1
  · change directData.mixedMaps[68]!.pairNumbers[9]! = 3881
    rw [mixed_numbers_code068]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (57,62) 0 1 4 5 68
      masks057 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[68]!.signs[9]! = 1
    rw [mixed_signs_code068]
    decide
  · exact Or.inl rfl

theorem mixed_row_code068_index010 :
    MixedNaturalRow directData (68 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 68 10 536 (8,0) 1
  · change directData.mixedMaps[68]!.pairNumbers[10]! = 536
    rw [mixed_numbers_code068]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (8,0) 4 4 0 0 68
      masks008 masks000 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[68]!.signs[10]! = 1
    rw [mixed_signs_code068]
    decide
  · exact Or.inl rfl

theorem mixed_row_code068_index011 :
    MixedNaturalRow directData (68 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 68 11 604 (9,1) 1
  · change directData.mixedMaps[68]!.pairNumbers[11]! = 604
    rw [mixed_numbers_code068]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (9,1) 12 4 8 0 68
      masks009 masks001 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[68]!.signs[11]! = 1
    rw [mixed_signs_code068]
    decide
  · exact Or.inl rfl

theorem mixed_row_code068_index012 :
    MixedNaturalRow directData (68 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 68 12 672 (10,2) 1
  · change directData.mixedMaps[68]!.pairNumbers[12]! = 672
    rw [mixed_numbers_code068]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (10,2) 12 12 8 8 68
      masks010 masks002 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[68]!.signs[12]! = 1
    rw [mixed_signs_code068]
    decide
  · exact Or.inl rfl

theorem mixed_row_code068_index013 :
    MixedNaturalRow directData (68 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 68 13 740 (11,3) 1
  · change directData.mixedMaps[68]!.pairNumbers[13]! = 740
    rw [mixed_numbers_code068]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (11,3) 4 12 0 8 68
      masks011 masks003 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[68]!.signs[13]! = 1
    rw [mixed_signs_code068]
    decide
  · exact Or.inl rfl

theorem mixed_row_code068_index014 :
    MixedNaturalRow directData (68 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 68 14 1423 (21,16) 1
  · change directData.mixedMaps[68]!.pairNumbers[14]! = 1423
    rw [mixed_numbers_code068]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (21,16) 6 4 2 0 68
      masks021 masks016 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[68]!.signs[14]! = 1
    rw [mixed_signs_code068]
    decide
  · exact Or.inl rfl

theorem mixed_row_code068_index015 :
    MixedNaturalRow directData (68 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 68 15 1899 (28,23) 1
  · change directData.mixedMaps[68]!.pairNumbers[15]! = 1899
    rw [mixed_numbers_code068]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (28,23) 6 6 2 2 68
      masks028 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[68]!.signs[15]! = 1
    rw [mixed_signs_code068]
    decide
  · exact Or.inl rfl

theorem mixed_row_code068_index016 :
    MixedNaturalRow directData (68 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 68 16 2375 (35,30) 1
  · change directData.mixedMaps[68]!.pairNumbers[16]! = 2375
    rw [mixed_numbers_code068]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (35,30) 4 6 0 2 68
      masks035 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[68]!.signs[16]! = 1
    rw [mixed_signs_code068]
    decide
  · exact Or.inl rfl

theorem mixed_row_code068_index017 :
    MixedNaturalRow directData (68 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 68 17 2851 (42,37) 1
  · change directData.mixedMaps[68]!.pairNumbers[17]! = 2851
    rw [mixed_numbers_code068]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (42,37) 5 4 1 0 68
      masks042 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[68]!.signs[17]! = 1
    rw [mixed_signs_code068]
    decide
  · exact Or.inl rfl

theorem mixed_row_code068_index018 :
    MixedNaturalRow directData (68 : Fin 256) 18 := by
  apply mixed_natural_row_of_queries directData 68 18 3531 (52,47) 1
  · change directData.mixedMaps[68]!.pairNumbers[18]! = 3531
    rw [mixed_numbers_code068]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (52,47) 5 5 1 1 68
      masks052 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[68]!.signs[18]! = 1
    rw [mixed_signs_code068]
    decide
  · exact Or.inl rfl

theorem mixed_row_code068_index019 :
    MixedNaturalRow directData (68 : Fin 256) 19 := by
  apply mixed_natural_row_of_queries directData 68 19 4211 (62,57) 1
  · change directData.mixedMaps[68]!.pairNumbers[19]! = 4211
    rw [mixed_numbers_code068]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (62,57) 4 5 0 1 68
      masks062 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[68]!.signs[19]! = 1
    rw [mixed_signs_code068]
    decide
  · exact Or.inl rfl

theorem mixed_row_code068_index020 :
    MixedNaturalRow directData (68 : Fin 256) 20 := by
  apply mixed_natural_row_of_queries directData 68 20 280 (4,12) (-1)
  · change directData.mixedMaps[68]!.pairNumbers[20]! = 280
    rw [mixed_numbers_code068]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (4,12) 4 0 0 4 68
      masks004 masks012 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[68]!.signs[20]! = (-1)
    rw [mixed_signs_code068]
    decide
  · exact Or.inr rfl

theorem mixed_row_code068_index021 :
    MixedNaturalRow directData (68 : Fin 256) 21 := by
  apply mixed_natural_row_of_queries directData 68 21 348 (5,13) (-1)
  · change directData.mixedMaps[68]!.pairNumbers[21]! = 348
    rw [mixed_numbers_code068]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (5,13) 12 0 8 4 68
      masks005 masks013 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[68]!.signs[21]! = (-1)
    rw [mixed_signs_code068]
    decide
  · exact Or.inr rfl

theorem mixed_row_code068_index022 :
    MixedNaturalRow directData (68 : Fin 256) 22 := by
  apply mixed_natural_row_of_queries directData 68 22 416 (6,14) (-1)
  · change directData.mixedMaps[68]!.pairNumbers[22]! = 416
    rw [mixed_numbers_code068]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (6,14) 12 8 8 12 68
      masks006 masks014 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[68]!.signs[22]! = (-1)
    rw [mixed_signs_code068]
    decide
  · exact Or.inr rfl

theorem mixed_row_code068_index023 :
    MixedNaturalRow directData (68 : Fin 256) 23 := by
  apply mixed_natural_row_of_queries directData 68 23 484 (7,15) (-1)
  · change directData.mixedMaps[68]!.pairNumbers[23]! = 484
    rw [mixed_numbers_code068]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (7,15) 4 8 0 12 68
      masks007 masks015 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[68]!.signs[23]! = (-1)
    rw [mixed_signs_code068]
    decide
  · exact Or.inr rfl

theorem mixed_row_code068_index024 :
    MixedNaturalRow directData (68 : Fin 256) 24 := by
  apply mixed_natural_row_of_queries directData 68 24 1362 (20,22) (-1)
  · change directData.mixedMaps[68]!.pairNumbers[24]! = 1362
    rw [mixed_numbers_code068]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (20,22) 6 0 2 4 68
      masks020 masks022 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[68]!.signs[24]! = (-1)
    rw [mixed_signs_code068]
    decide
  · exact Or.inr rfl

theorem mixed_row_code068_index025 :
    MixedNaturalRow directData (68 : Fin 256) 25 := by
  apply mixed_natural_row_of_queries directData 68 25 1838 (27,29) (-1)
  · change directData.mixedMaps[68]!.pairNumbers[25]! = 1838
    rw [mixed_numbers_code068]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (27,29) 6 2 2 6 68
      masks027 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[68]!.signs[25]! = (-1)
    rw [mixed_signs_code068]
    decide
  · exact Or.inr rfl

theorem mixed_row_code068_index026 :
    MixedNaturalRow directData (68 : Fin 256) 26 := by
  apply mixed_natural_row_of_queries directData 68 26 2314 (34,36) (-1)
  · change directData.mixedMaps[68]!.pairNumbers[26]! = 2314
    rw [mixed_numbers_code068]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (34,36) 4 2 0 6 68
      masks034 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[68]!.signs[26]! = (-1)
    rw [mixed_signs_code068]
    decide
  · exact Or.inr rfl

theorem mixed_row_code068_index027 :
    MixedNaturalRow directData (68 : Fin 256) 27 := by
  apply mixed_natural_row_of_queries directData 68 27 2790 (41,43) (-1)
  · change directData.mixedMaps[68]!.pairNumbers[27]! = 2790
    rw [mixed_numbers_code068]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (41,43) 5 0 1 4 68
      masks041 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[68]!.signs[27]! = (-1)
    rw [mixed_signs_code068]
    decide
  · exact Or.inr rfl

theorem mixed_row_code068_index028 :
    MixedNaturalRow directData (68 : Fin 256) 28 := by
  apply mixed_natural_row_of_queries directData 68 28 3470 (51,53) (-1)
  · change directData.mixedMaps[68]!.pairNumbers[28]! = 3470
    rw [mixed_numbers_code068]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (51,53) 5 1 1 5 68
      masks051 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[68]!.signs[28]! = (-1)
    rw [mixed_signs_code068]
    decide
  · exact Or.inr rfl

theorem mixed_row_code068_index029 :
    MixedNaturalRow directData (68 : Fin 256) 29 := by
  apply mixed_natural_row_of_queries directData 68 29 4150 (61,63) (-1)
  · change directData.mixedMaps[68]!.pairNumbers[29]! = 4150
    rw [mixed_numbers_code068]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (61,63) 4 1 0 5 68
      masks061 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[68]!.signs[29]! = (-1)
    rw [mixed_signs_code068]
    decide
  · exact Or.inr rfl

theorem mixed_row_code068_index030 :
    MixedNaturalRow directData (68 : Fin 256) 30 := by
  apply mixed_natural_row_of_queries directData 68 30 808 (12,4) (-1)
  · change directData.mixedMaps[68]!.pairNumbers[30]! = 808
    rw [mixed_numbers_code068]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (12,4) 0 4 4 0 68
      masks012 masks004 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[68]!.signs[30]! = (-1)
    rw [mixed_signs_code068]
    decide
  · exact Or.inr rfl

theorem mixed_row_code068_index031 :
    MixedNaturalRow directData (68 : Fin 256) 31 := by
  apply mixed_natural_row_of_queries directData 68 31 876 (13,5) (-1)
  · change directData.mixedMaps[68]!.pairNumbers[31]! = 876
    rw [mixed_numbers_code068]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (13,5) 8 4 12 0 68
      masks013 masks005 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[68]!.signs[31]! = (-1)
    rw [mixed_signs_code068]
    decide
  · exact Or.inr rfl

theorem mixed_row_code068_index032 :
    MixedNaturalRow directData (68 : Fin 256) 32 := by
  apply mixed_natural_row_of_queries directData 68 32 944 (14,6) (-1)
  · change directData.mixedMaps[68]!.pairNumbers[32]! = 944
    rw [mixed_numbers_code068]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (14,6) 8 12 12 8 68
      masks014 masks006 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[68]!.signs[32]! = (-1)
    rw [mixed_signs_code068]
    decide
  · exact Or.inr rfl

theorem mixed_row_code068_index033 :
    MixedNaturalRow directData (68 : Fin 256) 33 := by
  apply mixed_natural_row_of_queries directData 68 33 1012 (15,7) (-1)
  · change directData.mixedMaps[68]!.pairNumbers[33]! = 1012
    rw [mixed_numbers_code068]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (15,7) 0 12 4 8 68
      masks015 masks007 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[68]!.signs[33]! = (-1)
    rw [mixed_signs_code068]
    decide
  · exact Or.inr rfl

theorem mixed_row_code068_index034 :
    MixedNaturalRow directData (68 : Fin 256) 34 := by
  apply mixed_natural_row_of_queries directData 68 34 1494 (22,20) (-1)
  · change directData.mixedMaps[68]!.pairNumbers[34]! = 1494
    rw [mixed_numbers_code068]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (22,20) 2 4 6 0 68
      masks022 masks020 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[68]!.signs[34]! = (-1)
    rw [mixed_signs_code068]
    decide
  · exact Or.inr rfl

theorem mixed_row_code068_index035 :
    MixedNaturalRow directData (68 : Fin 256) 35 := by
  apply mixed_natural_row_of_queries directData 68 35 1970 (29,27) (-1)
  · change directData.mixedMaps[68]!.pairNumbers[35]! = 1970
    rw [mixed_numbers_code068]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (29,27) 2 6 6 2 68
      masks029 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[68]!.signs[35]! = (-1)
    rw [mixed_signs_code068]
    decide
  · exact Or.inr rfl

theorem mixed_row_code068_index036 :
    MixedNaturalRow directData (68 : Fin 256) 36 := by
  apply mixed_natural_row_of_queries directData 68 36 2446 (36,34) (-1)
  · change directData.mixedMaps[68]!.pairNumbers[36]! = 2446
    rw [mixed_numbers_code068]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (36,34) 0 6 4 2 68
      masks036 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[68]!.signs[36]! = (-1)
    rw [mixed_signs_code068]
    decide
  · exact Or.inr rfl

theorem mixed_row_code068_index037 :
    MixedNaturalRow directData (68 : Fin 256) 37 := by
  apply mixed_natural_row_of_queries directData 68 37 2922 (43,41) (-1)
  · change directData.mixedMaps[68]!.pairNumbers[37]! = 2922
    rw [mixed_numbers_code068]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (43,41) 1 4 5 0 68
      masks043 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[68]!.signs[37]! = (-1)
    rw [mixed_signs_code068]
    decide
  · exact Or.inr rfl

theorem mixed_row_code068_index038 :
    MixedNaturalRow directData (68 : Fin 256) 38 := by
  apply mixed_natural_row_of_queries directData 68 38 3602 (53,51) (-1)
  · change directData.mixedMaps[68]!.pairNumbers[38]! = 3602
    rw [mixed_numbers_code068]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (53,51) 1 5 5 1 68
      masks053 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[68]!.signs[38]! = (-1)
    rw [mixed_signs_code068]
    decide
  · exact Or.inr rfl

theorem mixed_row_code068_index039 :
    MixedNaturalRow directData (68 : Fin 256) 39 := by
  apply mixed_natural_row_of_queries directData 68 39 4282 (63,61) (-1)
  · change directData.mixedMaps[68]!.pairNumbers[39]! = 4282
    rw [mixed_numbers_code068]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (63,61) 0 5 4 1 68
      masks063 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[68]!.signs[39]! = (-1)
    rw [mixed_signs_code068]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code068 :
    ∀ i : Fin ((mixedCoordinates directData).gram 68).dimension,
      MixedRowSound directData (68 : Fin 256) i := by
  apply mixed_rows_of_natural directData 68 40 mixed_dimension_code068
  intro j
  fin_cases j
  · exact mixed_row_code068_index000
  · exact mixed_row_code068_index001
  · exact mixed_row_code068_index002
  · exact mixed_row_code068_index003
  · exact mixed_row_code068_index004
  · exact mixed_row_code068_index005
  · exact mixed_row_code068_index006
  · exact mixed_row_code068_index007
  · exact mixed_row_code068_index008
  · exact mixed_row_code068_index009
  · exact mixed_row_code068_index010
  · exact mixed_row_code068_index011
  · exact mixed_row_code068_index012
  · exact mixed_row_code068_index013
  · exact mixed_row_code068_index014
  · exact mixed_row_code068_index015
  · exact mixed_row_code068_index016
  · exact mixed_row_code068_index017
  · exact mixed_row_code068_index018
  · exact mixed_row_code068_index019
  · exact mixed_row_code068_index020
  · exact mixed_row_code068_index021
  · exact mixed_row_code068_index022
  · exact mixed_row_code068_index023
  · exact mixed_row_code068_index024
  · exact mixed_row_code068_index025
  · exact mixed_row_code068_index026
  · exact mixed_row_code068_index027
  · exact mixed_row_code068_index028
  · exact mixed_row_code068_index029
  · exact mixed_row_code068_index030
  · exact mixed_row_code068_index031
  · exact mixed_row_code068_index032
  · exact mixed_row_code068_index033
  · exact mixed_row_code068_index034
  · exact mixed_row_code068_index035
  · exact mixed_row_code068_index036
  · exact mixed_row_code068_index037
  · exact mixed_row_code068_index038
  · exact mixed_row_code068_index039

end PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data
