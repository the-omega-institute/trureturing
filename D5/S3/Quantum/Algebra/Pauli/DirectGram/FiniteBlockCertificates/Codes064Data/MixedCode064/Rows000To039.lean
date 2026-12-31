/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/MixedCode064/Rows000To039
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite mixed_rows_code064 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/MixedCode064/Rows000To039.mixed_rows_code064
   digest: Exact mixed_rows_code064 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes064Data.Code064Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code064_index000 :
    MixedNaturalRow directData (64 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 64 0 12 (0,12) 1
  · change directData.mixedMaps[64]!.pairNumbers[0]! = 12
    rw [mixed_numbers_code064]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (0,12) 0 0 0 4 64
      masks000 masks012 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[64]!.signs[0]! = 1
    rw [mixed_signs_code064]
    decide
  · exact Or.inl rfl

theorem mixed_row_code064_index001 :
    MixedNaturalRow directData (64 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 64 1 80 (1,13) 1
  · change directData.mixedMaps[64]!.pairNumbers[1]! = 80
    rw [mixed_numbers_code064]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (1,13) 8 0 8 4 64
      masks001 masks013 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[64]!.signs[1]! = 1
    rw [mixed_signs_code064]
    decide
  · exact Or.inl rfl

theorem mixed_row_code064_index002 :
    MixedNaturalRow directData (64 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 64 2 148 (2,14) 1
  · change directData.mixedMaps[64]!.pairNumbers[2]! = 148
    rw [mixed_numbers_code064]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (2,14) 8 8 8 12 64
      masks002 masks014 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[64]!.signs[2]! = 1
    rw [mixed_signs_code064]
    decide
  · exact Or.inl rfl

theorem mixed_row_code064_index003 :
    MixedNaturalRow directData (64 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 64 3 216 (3,15) 1
  · change directData.mixedMaps[64]!.pairNumbers[3]! = 216
    rw [mixed_numbers_code064]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (3,15) 0 8 0 12 64
      masks003 masks015 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[64]!.signs[3]! = 1
    rw [mixed_signs_code064]
    decide
  · exact Or.inl rfl

theorem mixed_row_code064_index004 :
    MixedNaturalRow directData (64 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 64 4 1094 (16,22) 1
  · change directData.mixedMaps[64]!.pairNumbers[4]! = 1094
    rw [mixed_numbers_code064]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (16,22) 2 0 2 4 64
      masks016 masks022 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[64]!.signs[4]! = 1
    rw [mixed_signs_code064]
    decide
  · exact Or.inl rfl

theorem mixed_row_code064_index005 :
    MixedNaturalRow directData (64 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 64 5 1570 (23,29) 1
  · change directData.mixedMaps[64]!.pairNumbers[5]! = 1570
    rw [mixed_numbers_code064]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (23,29) 2 2 2 6 64
      masks023 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[64]!.signs[5]! = 1
    rw [mixed_signs_code064]
    decide
  · exact Or.inl rfl

theorem mixed_row_code064_index006 :
    MixedNaturalRow directData (64 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 64 6 2046 (30,36) 1
  · change directData.mixedMaps[64]!.pairNumbers[6]! = 2046
    rw [mixed_numbers_code064]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (30,36) 0 2 0 6 64
      masks030 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[64]!.signs[6]! = 1
    rw [mixed_signs_code064]
    decide
  · exact Or.inl rfl

theorem mixed_row_code064_index007 :
    MixedNaturalRow directData (64 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 64 7 2522 (37,43) 1
  · change directData.mixedMaps[64]!.pairNumbers[7]! = 2522
    rw [mixed_numbers_code064]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (37,43) 1 0 1 4 64
      masks037 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[64]!.signs[7]! = 1
    rw [mixed_signs_code064]
    decide
  · exact Or.inl rfl

theorem mixed_row_code064_index008 :
    MixedNaturalRow directData (64 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 64 8 3202 (47,53) 1
  · change directData.mixedMaps[64]!.pairNumbers[8]! = 3202
    rw [mixed_numbers_code064]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (47,53) 1 1 1 5 64
      masks047 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[64]!.signs[8]! = 1
    rw [mixed_signs_code064]
    decide
  · exact Or.inl rfl

theorem mixed_row_code064_index009 :
    MixedNaturalRow directData (64 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 64 9 3882 (57,63) 1
  · change directData.mixedMaps[64]!.pairNumbers[9]! = 3882
    rw [mixed_numbers_code064]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (57,63) 0 1 0 5 64
      masks057 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[64]!.signs[9]! = 1
    rw [mixed_signs_code064]
    decide
  · exact Or.inl rfl

theorem mixed_row_code064_index010 :
    MixedNaturalRow directData (64 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 64 10 804 (12,0) 1
  · change directData.mixedMaps[64]!.pairNumbers[10]! = 804
    rw [mixed_numbers_code064]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (12,0) 0 4 0 0 64
      masks012 masks000 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[64]!.signs[10]! = 1
    rw [mixed_signs_code064]
    decide
  · exact Or.inl rfl

theorem mixed_row_code064_index011 :
    MixedNaturalRow directData (64 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 64 11 872 (13,1) 1
  · change directData.mixedMaps[64]!.pairNumbers[11]! = 872
    rw [mixed_numbers_code064]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (13,1) 8 4 8 0 64
      masks013 masks001 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[64]!.signs[11]! = 1
    rw [mixed_signs_code064]
    decide
  · exact Or.inl rfl

theorem mixed_row_code064_index012 :
    MixedNaturalRow directData (64 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 64 12 940 (14,2) 1
  · change directData.mixedMaps[64]!.pairNumbers[12]! = 940
    rw [mixed_numbers_code064]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (14,2) 8 12 8 8 64
      masks014 masks002 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[64]!.signs[12]! = 1
    rw [mixed_signs_code064]
    decide
  · exact Or.inl rfl

theorem mixed_row_code064_index013 :
    MixedNaturalRow directData (64 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 64 13 1008 (15,3) 1
  · change directData.mixedMaps[64]!.pairNumbers[13]! = 1008
    rw [mixed_numbers_code064]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (15,3) 0 12 0 8 64
      masks015 masks003 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[64]!.signs[13]! = 1
    rw [mixed_signs_code064]
    decide
  · exact Or.inl rfl

theorem mixed_row_code064_index014 :
    MixedNaturalRow directData (64 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 64 14 1490 (22,16) 1
  · change directData.mixedMaps[64]!.pairNumbers[14]! = 1490
    rw [mixed_numbers_code064]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (22,16) 2 4 2 0 64
      masks022 masks016 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[64]!.signs[14]! = 1
    rw [mixed_signs_code064]
    decide
  · exact Or.inl rfl

theorem mixed_row_code064_index015 :
    MixedNaturalRow directData (64 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 64 15 1966 (29,23) 1
  · change directData.mixedMaps[64]!.pairNumbers[15]! = 1966
    rw [mixed_numbers_code064]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (29,23) 2 6 2 2 64
      masks029 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[64]!.signs[15]! = 1
    rw [mixed_signs_code064]
    decide
  · exact Or.inl rfl

theorem mixed_row_code064_index016 :
    MixedNaturalRow directData (64 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 64 16 2442 (36,30) 1
  · change directData.mixedMaps[64]!.pairNumbers[16]! = 2442
    rw [mixed_numbers_code064]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (36,30) 0 6 0 2 64
      masks036 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[64]!.signs[16]! = 1
    rw [mixed_signs_code064]
    decide
  · exact Or.inl rfl

theorem mixed_row_code064_index017 :
    MixedNaturalRow directData (64 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 64 17 2918 (43,37) 1
  · change directData.mixedMaps[64]!.pairNumbers[17]! = 2918
    rw [mixed_numbers_code064]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (43,37) 1 4 1 0 64
      masks043 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[64]!.signs[17]! = 1
    rw [mixed_signs_code064]
    decide
  · exact Or.inl rfl

theorem mixed_row_code064_index018 :
    MixedNaturalRow directData (64 : Fin 256) 18 := by
  apply mixed_natural_row_of_queries directData 64 18 3598 (53,47) 1
  · change directData.mixedMaps[64]!.pairNumbers[18]! = 3598
    rw [mixed_numbers_code064]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (53,47) 1 5 1 1 64
      masks053 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[64]!.signs[18]! = 1
    rw [mixed_signs_code064]
    decide
  · exact Or.inl rfl

theorem mixed_row_code064_index019 :
    MixedNaturalRow directData (64 : Fin 256) 19 := by
  apply mixed_natural_row_of_queries directData 64 19 4278 (63,57) 1
  · change directData.mixedMaps[64]!.pairNumbers[19]! = 4278
    rw [mixed_numbers_code064]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (63,57) 0 5 0 1 64
      masks063 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[64]!.signs[19]! = 1
    rw [mixed_signs_code064]
    decide
  · exact Or.inl rfl

theorem mixed_row_code064_index020 :
    MixedNaturalRow directData (64 : Fin 256) 20 := by
  apply mixed_natural_row_of_queries directData 64 20 540 (8,4) (-1)
  · change directData.mixedMaps[64]!.pairNumbers[20]! = 540
    rw [mixed_numbers_code064]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (8,4) 4 4 4 0 64
      masks008 masks004 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[64]!.signs[20]! = (-1)
    rw [mixed_signs_code064]
    decide
  · exact Or.inr rfl

theorem mixed_row_code064_index021 :
    MixedNaturalRow directData (64 : Fin 256) 21 := by
  apply mixed_natural_row_of_queries directData 64 21 608 (9,5) (-1)
  · change directData.mixedMaps[64]!.pairNumbers[21]! = 608
    rw [mixed_numbers_code064]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (9,5) 12 4 12 0 64
      masks009 masks005 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[64]!.signs[21]! = (-1)
    rw [mixed_signs_code064]
    decide
  · exact Or.inr rfl

theorem mixed_row_code064_index022 :
    MixedNaturalRow directData (64 : Fin 256) 22 := by
  apply mixed_natural_row_of_queries directData 64 22 676 (10,6) (-1)
  · change directData.mixedMaps[64]!.pairNumbers[22]! = 676
    rw [mixed_numbers_code064]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (10,6) 12 12 12 8 64
      masks010 masks006 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[64]!.signs[22]! = (-1)
    rw [mixed_signs_code064]
    decide
  · exact Or.inr rfl

theorem mixed_row_code064_index023 :
    MixedNaturalRow directData (64 : Fin 256) 23 := by
  apply mixed_natural_row_of_queries directData 64 23 744 (11,7) (-1)
  · change directData.mixedMaps[64]!.pairNumbers[23]! = 744
    rw [mixed_numbers_code064]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (11,7) 4 12 4 8 64
      masks011 masks007 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[64]!.signs[23]! = (-1)
    rw [mixed_signs_code064]
    decide
  · exact Or.inr rfl

theorem mixed_row_code064_index024 :
    MixedNaturalRow directData (64 : Fin 256) 24 := by
  apply mixed_natural_row_of_queries directData 64 24 1427 (21,20) (-1)
  · change directData.mixedMaps[64]!.pairNumbers[24]! = 1427
    rw [mixed_numbers_code064]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (21,20) 6 4 6 0 64
      masks021 masks020 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[64]!.signs[24]! = (-1)
    rw [mixed_signs_code064]
    decide
  · exact Or.inr rfl

theorem mixed_row_code064_index025 :
    MixedNaturalRow directData (64 : Fin 256) 25 := by
  apply mixed_natural_row_of_queries directData 64 25 1903 (28,27) (-1)
  · change directData.mixedMaps[64]!.pairNumbers[25]! = 1903
    rw [mixed_numbers_code064]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (28,27) 6 6 6 2 64
      masks028 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[64]!.signs[25]! = (-1)
    rw [mixed_signs_code064]
    decide
  · exact Or.inr rfl

theorem mixed_row_code064_index026 :
    MixedNaturalRow directData (64 : Fin 256) 26 := by
  apply mixed_natural_row_of_queries directData 64 26 2379 (35,34) (-1)
  · change directData.mixedMaps[64]!.pairNumbers[26]! = 2379
    rw [mixed_numbers_code064]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (35,34) 4 6 4 2 64
      masks035 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[64]!.signs[26]! = (-1)
    rw [mixed_signs_code064]
    decide
  · exact Or.inr rfl

theorem mixed_row_code064_index027 :
    MixedNaturalRow directData (64 : Fin 256) 27 := by
  apply mixed_natural_row_of_queries directData 64 27 2855 (42,41) (-1)
  · change directData.mixedMaps[64]!.pairNumbers[27]! = 2855
    rw [mixed_numbers_code064]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (42,41) 5 4 5 0 64
      masks042 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[64]!.signs[27]! = (-1)
    rw [mixed_signs_code064]
    decide
  · exact Or.inr rfl

theorem mixed_row_code064_index028 :
    MixedNaturalRow directData (64 : Fin 256) 28 := by
  apply mixed_natural_row_of_queries directData 64 28 3535 (52,51) (-1)
  · change directData.mixedMaps[64]!.pairNumbers[28]! = 3535
    rw [mixed_numbers_code064]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (52,51) 5 5 5 1 64
      masks052 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[64]!.signs[28]! = (-1)
    rw [mixed_signs_code064]
    decide
  · exact Or.inr rfl

theorem mixed_row_code064_index029 :
    MixedNaturalRow directData (64 : Fin 256) 29 := by
  apply mixed_natural_row_of_queries directData 64 29 4215 (62,61) (-1)
  · change directData.mixedMaps[64]!.pairNumbers[29]! = 4215
    rw [mixed_numbers_code064]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (62,61) 4 5 4 1 64
      masks062 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[64]!.signs[29]! = (-1)
    rw [mixed_signs_code064]
    decide
  · exact Or.inr rfl

theorem mixed_row_code064_index030 :
    MixedNaturalRow directData (64 : Fin 256) 30 := by
  apply mixed_natural_row_of_queries directData 64 30 276 (4,8) (-1)
  · change directData.mixedMaps[64]!.pairNumbers[30]! = 276
    rw [mixed_numbers_code064]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (4,8) 4 0 4 4 64
      masks004 masks008 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[64]!.signs[30]! = (-1)
    rw [mixed_signs_code064]
    decide
  · exact Or.inr rfl

theorem mixed_row_code064_index031 :
    MixedNaturalRow directData (64 : Fin 256) 31 := by
  apply mixed_natural_row_of_queries directData 64 31 344 (5,9) (-1)
  · change directData.mixedMaps[64]!.pairNumbers[31]! = 344
    rw [mixed_numbers_code064]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (5,9) 12 0 12 4 64
      masks005 masks009 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[64]!.signs[31]! = (-1)
    rw [mixed_signs_code064]
    decide
  · exact Or.inr rfl

theorem mixed_row_code064_index032 :
    MixedNaturalRow directData (64 : Fin 256) 32 := by
  apply mixed_natural_row_of_queries directData 64 32 412 (6,10) (-1)
  · change directData.mixedMaps[64]!.pairNumbers[32]! = 412
    rw [mixed_numbers_code064]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (6,10) 12 8 12 12 64
      masks006 masks010 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[64]!.signs[32]! = (-1)
    rw [mixed_signs_code064]
    decide
  · exact Or.inr rfl

theorem mixed_row_code064_index033 :
    MixedNaturalRow directData (64 : Fin 256) 33 := by
  apply mixed_natural_row_of_queries directData 64 33 480 (7,11) (-1)
  · change directData.mixedMaps[64]!.pairNumbers[33]! = 480
    rw [mixed_numbers_code064]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (7,11) 4 8 4 12 64
      masks007 masks011 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[64]!.signs[33]! = (-1)
    rw [mixed_signs_code064]
    decide
  · exact Or.inr rfl

theorem mixed_row_code064_index034 :
    MixedNaturalRow directData (64 : Fin 256) 34 := by
  apply mixed_natural_row_of_queries directData 64 34 1361 (20,21) (-1)
  · change directData.mixedMaps[64]!.pairNumbers[34]! = 1361
    rw [mixed_numbers_code064]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (20,21) 6 0 6 4 64
      masks020 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[64]!.signs[34]! = (-1)
    rw [mixed_signs_code064]
    decide
  · exact Or.inr rfl

theorem mixed_row_code064_index035 :
    MixedNaturalRow directData (64 : Fin 256) 35 := by
  apply mixed_natural_row_of_queries directData 64 35 1837 (27,28) (-1)
  · change directData.mixedMaps[64]!.pairNumbers[35]! = 1837
    rw [mixed_numbers_code064]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (27,28) 6 2 6 6 64
      masks027 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[64]!.signs[35]! = (-1)
    rw [mixed_signs_code064]
    decide
  · exact Or.inr rfl

theorem mixed_row_code064_index036 :
    MixedNaturalRow directData (64 : Fin 256) 36 := by
  apply mixed_natural_row_of_queries directData 64 36 2313 (34,35) (-1)
  · change directData.mixedMaps[64]!.pairNumbers[36]! = 2313
    rw [mixed_numbers_code064]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (34,35) 4 2 4 6 64
      masks034 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[64]!.signs[36]! = (-1)
    rw [mixed_signs_code064]
    decide
  · exact Or.inr rfl

theorem mixed_row_code064_index037 :
    MixedNaturalRow directData (64 : Fin 256) 37 := by
  apply mixed_natural_row_of_queries directData 64 37 2789 (41,42) (-1)
  · change directData.mixedMaps[64]!.pairNumbers[37]! = 2789
    rw [mixed_numbers_code064]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (41,42) 5 0 5 4 64
      masks041 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[64]!.signs[37]! = (-1)
    rw [mixed_signs_code064]
    decide
  · exact Or.inr rfl

theorem mixed_row_code064_index038 :
    MixedNaturalRow directData (64 : Fin 256) 38 := by
  apply mixed_natural_row_of_queries directData 64 38 3469 (51,52) (-1)
  · change directData.mixedMaps[64]!.pairNumbers[38]! = 3469
    rw [mixed_numbers_code064]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (51,52) 5 1 5 5 64
      masks051 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[64]!.signs[38]! = (-1)
    rw [mixed_signs_code064]
    decide
  · exact Or.inr rfl

theorem mixed_row_code064_index039 :
    MixedNaturalRow directData (64 : Fin 256) 39 := by
  apply mixed_natural_row_of_queries directData 64 39 4149 (61,62) (-1)
  · change directData.mixedMaps[64]!.pairNumbers[39]! = 4149
    rw [mixed_numbers_code064]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (61,62) 4 1 4 5 64
      masks061 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[64]!.signs[39]! = (-1)
    rw [mixed_signs_code064]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code064 :
    ∀ i : Fin ((mixedCoordinates directData).gram 64).dimension,
      MixedRowSound directData (64 : Fin 256) i := by
  apply mixed_rows_of_natural directData 64 40 mixed_dimension_code064
  intro j
  fin_cases j
  · exact mixed_row_code064_index000
  · exact mixed_row_code064_index001
  · exact mixed_row_code064_index002
  · exact mixed_row_code064_index003
  · exact mixed_row_code064_index004
  · exact mixed_row_code064_index005
  · exact mixed_row_code064_index006
  · exact mixed_row_code064_index007
  · exact mixed_row_code064_index008
  · exact mixed_row_code064_index009
  · exact mixed_row_code064_index010
  · exact mixed_row_code064_index011
  · exact mixed_row_code064_index012
  · exact mixed_row_code064_index013
  · exact mixed_row_code064_index014
  · exact mixed_row_code064_index015
  · exact mixed_row_code064_index016
  · exact mixed_row_code064_index017
  · exact mixed_row_code064_index018
  · exact mixed_row_code064_index019
  · exact mixed_row_code064_index020
  · exact mixed_row_code064_index021
  · exact mixed_row_code064_index022
  · exact mixed_row_code064_index023
  · exact mixed_row_code064_index024
  · exact mixed_row_code064_index025
  · exact mixed_row_code064_index026
  · exact mixed_row_code064_index027
  · exact mixed_row_code064_index028
  · exact mixed_row_code064_index029
  · exact mixed_row_code064_index030
  · exact mixed_row_code064_index031
  · exact mixed_row_code064_index032
  · exact mixed_row_code064_index033
  · exact mixed_row_code064_index034
  · exact mixed_row_code064_index035
  · exact mixed_row_code064_index036
  · exact mixed_row_code064_index037
  · exact mixed_row_code064_index038
  · exact mixed_row_code064_index039

end PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data
