/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/MixedCode070/Rows000To027
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite mixed_rows_code070 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/MixedCode070/Rows000To027.mixed_rows_code070
   digest: Exact mixed_rows_code070 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes064Data.Code070Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code070_index000 :
    MixedNaturalRow directData (70 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 70 0 21 (0,21) 1
  · change directData.mixedMaps[70]!.pairNumbers[0]! = 21
    rw [mixed_numbers_code070]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (0,21) 0 0 6 4 70
      masks000 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[70]!.signs[0]! = 1
    rw [mixed_signs_code070]
    decide
  · exact Or.inl rfl

theorem mixed_row_code070_index001 :
    MixedNaturalRow directData (70 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 70 1 552 (8,16) 1
  · change directData.mixedMaps[70]!.pairNumbers[1]! = 552
    rw [mixed_numbers_code070]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (8,16) 4 4 2 0 70
      masks008 masks016 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[70]!.signs[1]! = 1
    rw [mixed_signs_code070]
    decide
  · exact Or.inl rfl

theorem mixed_row_code070_index002 :
    MixedNaturalRow directData (70 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 70 2 620 (9,17) 1
  · change directData.mixedMaps[70]!.pairNumbers[2]! = 620
    rw [mixed_numbers_code070]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (9,17) 12 4 10 0 70
      masks009 masks017 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[70]!.signs[2]! = 1
    rw [mixed_signs_code070]
    decide
  · exact Or.inl rfl

theorem mixed_row_code070_index003 :
    MixedNaturalRow directData (70 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 70 3 688 (10,18) 1
  · change directData.mixedMaps[70]!.pairNumbers[3]! = 688
    rw [mixed_numbers_code070]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (10,18) 12 12 10 8 70
      masks010 masks018 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[70]!.signs[3]! = 1
    rw [mixed_signs_code070]
    decide
  · exact Or.inl rfl

theorem mixed_row_code070_index004 :
    MixedNaturalRow directData (70 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 70 4 756 (11,19) 1
  · change directData.mixedMaps[70]!.pairNumbers[4]! = 756
    rw [mixed_numbers_code070]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (11,19) 4 12 2 8 70
      masks011 masks019 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[70]!.signs[4]! = 1
    rw [mixed_signs_code070]
    decide
  · exact Or.inl rfl

theorem mixed_row_code070_index005 :
    MixedNaturalRow directData (70 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 70 5 2858 (42,44) 1
  · change directData.mixedMaps[70]!.pairNumbers[5]! = 2858
    rw [mixed_numbers_code070]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (42,44) 5 4 3 0 70
      masks042 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[70]!.signs[5]! = 1
    rw [mixed_signs_code070]
    decide
  · exact Or.inl rfl

theorem mixed_row_code070_index006 :
    MixedNaturalRow directData (70 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 70 6 3538 (52,54) 1
  · change directData.mixedMaps[70]!.pairNumbers[6]! = 3538
    rw [mixed_numbers_code070]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (52,54) 5 5 3 1 70
      masks052 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[70]!.signs[6]! = 1
    rw [mixed_signs_code070]
    decide
  · exact Or.inl rfl

theorem mixed_row_code070_index007 :
    MixedNaturalRow directData (70 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 70 7 4218 (62,64) 1
  · change directData.mixedMaps[70]!.pairNumbers[7]! = 4218
    rw [mixed_numbers_code070]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (62,64) 4 5 2 1 70
      masks062 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[70]!.signs[7]! = 1
    rw [mixed_signs_code070]
    decide
  · exact Or.inl rfl

theorem mixed_row_code070_index008 :
    MixedNaturalRow directData (70 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 70 8 290 (4,22) (-1)
  · change directData.mixedMaps[70]!.pairNumbers[8]! = 290
    rw [mixed_numbers_code070]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (4,22) 4 0 2 4 70
      masks004 masks022 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[70]!.signs[8]! = (-1)
    rw [mixed_signs_code070]
    decide
  · exact Or.inr rfl

theorem mixed_row_code070_index009 :
    MixedNaturalRow directData (70 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 70 9 824 (12,20) (-1)
  · change directData.mixedMaps[70]!.pairNumbers[9]! = 824
    rw [mixed_numbers_code070]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (12,20) 0 4 6 0 70
      masks012 masks020 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[70]!.signs[9]! = (-1)
    rw [mixed_signs_code070]
    decide
  · exact Or.inr rfl

theorem mixed_row_code070_index010 :
    MixedNaturalRow directData (70 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 70 10 1080 (16,8) 1
  · change directData.mixedMaps[70]!.pairNumbers[10]! = 1080
    rw [mixed_numbers_code070]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (16,8) 2 0 4 4 70
      masks016 masks008 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[70]!.signs[10]! = 1
    rw [mixed_signs_code070]
    decide
  · exact Or.inl rfl

theorem mixed_row_code070_index011 :
    MixedNaturalRow directData (70 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 70 11 1148 (17,9) 1
  · change directData.mixedMaps[70]!.pairNumbers[11]! = 1148
    rw [mixed_numbers_code070]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (17,9) 10 0 12 4 70
      masks017 masks009 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[70]!.signs[11]! = 1
    rw [mixed_signs_code070]
    decide
  · exact Or.inl rfl

theorem mixed_row_code070_index012 :
    MixedNaturalRow directData (70 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 70 12 1216 (18,10) 1
  · change directData.mixedMaps[70]!.pairNumbers[12]! = 1216
    rw [mixed_numbers_code070]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (18,10) 10 8 12 12 70
      masks018 masks010 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[70]!.signs[12]! = 1
    rw [mixed_signs_code070]
    decide
  · exact Or.inl rfl

theorem mixed_row_code070_index013 :
    MixedNaturalRow directData (70 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 70 13 1284 (19,11) 1
  · change directData.mixedMaps[70]!.pairNumbers[13]! = 1284
    rw [mixed_numbers_code070]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (19,11) 2 8 4 12 70
      masks019 masks011 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[70]!.signs[13]! = 1
    rw [mixed_signs_code070]
    decide
  · exact Or.inl rfl

theorem mixed_row_code070_index014 :
    MixedNaturalRow directData (70 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 70 14 2990 (44,42) 1
  · change directData.mixedMaps[70]!.pairNumbers[14]! = 2990
    rw [mixed_numbers_code070]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (44,42) 3 0 5 4 70
      masks044 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[70]!.signs[14]! = 1
    rw [mixed_signs_code070]
    decide
  · exact Or.inl rfl

theorem mixed_row_code070_index015 :
    MixedNaturalRow directData (70 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 70 15 3670 (54,52) 1
  · change directData.mixedMaps[70]!.pairNumbers[15]! = 3670
    rw [mixed_numbers_code070]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (54,52) 3 1 5 5 70
      masks054 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[70]!.signs[15]! = 1
    rw [mixed_signs_code070]
    decide
  · exact Or.inl rfl

theorem mixed_row_code070_index016 :
    MixedNaturalRow directData (70 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 70 16 4350 (64,62) 1
  · change directData.mixedMaps[70]!.pairNumbers[16]! = 4350
    rw [mixed_numbers_code070]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (64,62) 2 1 4 5 70
      masks064 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[70]!.signs[16]! = 1
    rw [mixed_signs_code070]
    decide
  · exact Or.inl rfl

theorem mixed_row_code070_index017 :
    MixedNaturalRow directData (70 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 70 17 1407 (21,0) 1
  · change directData.mixedMaps[70]!.pairNumbers[17]! = 1407
    rw [mixed_numbers_code070]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (21,0) 6 4 0 0 70
      masks021 masks000 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[70]!.signs[17]! = 1
    rw [mixed_signs_code070]
    decide
  · exact Or.inl rfl

theorem mixed_row_code070_index018 :
    MixedNaturalRow directData (70 : Fin 256) 18 := by
  apply mixed_natural_row_of_queries directData 70 18 1352 (20,12) (-1)
  · change directData.mixedMaps[70]!.pairNumbers[18]! = 1352
    rw [mixed_numbers_code070]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (20,12) 6 0 0 4 70
      masks020 masks012 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[70]!.signs[18]! = (-1)
    rw [mixed_signs_code070]
    decide
  · exact Or.inr rfl

theorem mixed_row_code070_index019 :
    MixedNaturalRow directData (70 : Fin 256) 19 := by
  apply mixed_natural_row_of_queries directData 70 19 1478 (22,4) (-1)
  · change directData.mixedMaps[70]!.pairNumbers[19]! = 1478
    rw [mixed_numbers_code070]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (22,4) 2 4 4 0 70
      masks022 masks004 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[70]!.signs[19]! = (-1)
    rw [mixed_signs_code070]
    decide
  · exact Or.inr rfl

theorem mixed_row_code070_index020 :
    MixedNaturalRow directData (70 : Fin 256) 20 := by
  apply mixed_natural_row_of_queries directData 70 20 1576 (23,35) 1
  · change directData.mixedMaps[70]!.pairNumbers[20]! = 1576
    rw [mixed_numbers_code070]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (23,35) 2 2 4 6 70
      masks023 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[70]!.signs[20]! = 1
    rw [mixed_signs_code070]
    decide
  · exact Or.inl rfl

theorem mixed_row_code070_index021 :
    MixedNaturalRow directData (70 : Fin 256) 21 := by
  apply mixed_natural_row_of_queries directData 70 21 1906 (28,30) 1
  · change directData.mixedMaps[70]!.pairNumbers[21]! = 1906
    rw [mixed_numbers_code070]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (28,30) 6 6 0 2 70
      masks028 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[70]!.signs[21]! = 1
    rw [mixed_signs_code070]
    decide
  · exact Or.inl rfl

theorem mixed_row_code070_index022 :
    MixedNaturalRow directData (70 : Fin 256) 22 := by
  apply mixed_natural_row_of_queries directData 70 22 1845 (27,36) (-1)
  · change directData.mixedMaps[70]!.pairNumbers[22]! = 1845
    rw [mixed_numbers_code070]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (27,36) 6 2 0 6 70
      masks027 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[70]!.signs[22]! = (-1)
    rw [mixed_signs_code070]
    decide
  · exact Or.inr rfl

theorem mixed_row_code070_index023 :
    MixedNaturalRow directData (70 : Fin 256) 23 := by
  apply mixed_natural_row_of_queries directData 70 23 1977 (29,34) (-1)
  · change directData.mixedMaps[70]!.pairNumbers[23]! = 1977
    rw [mixed_numbers_code070]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (29,34) 2 6 4 2 70
      masks029 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[70]!.signs[23]! = (-1)
    rw [mixed_signs_code070]
    decide
  · exact Or.inr rfl

theorem mixed_row_code070_index024 :
    MixedNaturalRow directData (70 : Fin 256) 24 := by
  apply mixed_natural_row_of_queries directData 70 24 2038 (30,28) 1
  · change directData.mixedMaps[70]!.pairNumbers[24]! = 2038
    rw [mixed_numbers_code070]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (30,28) 0 2 6 6 70
      masks030 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[70]!.signs[24]! = 1
    rw [mixed_signs_code070]
    decide
  · exact Or.inl rfl

theorem mixed_row_code070_index025 :
    MixedNaturalRow directData (70 : Fin 256) 25 := by
  apply mixed_natural_row_of_queries directData 70 25 2368 (35,23) 1
  · change directData.mixedMaps[70]!.pairNumbers[25]! = 2368
    rw [mixed_numbers_code070]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (35,23) 4 6 2 2 70
      masks035 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[70]!.signs[25]! = 1
    rw [mixed_signs_code070]
    decide
  · exact Or.inl rfl

theorem mixed_row_code070_index026 :
    MixedNaturalRow directData (70 : Fin 256) 26 := by
  apply mixed_natural_row_of_queries directData 70 26 2307 (34,29) (-1)
  · change directData.mixedMaps[70]!.pairNumbers[26]! = 2307
    rw [mixed_numbers_code070]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (34,29) 4 2 2 6 70
      masks034 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[70]!.signs[26]! = (-1)
    rw [mixed_signs_code070]
    decide
  · exact Or.inr rfl

theorem mixed_row_code070_index027 :
    MixedNaturalRow directData (70 : Fin 256) 27 := by
  apply mixed_natural_row_of_queries directData 70 27 2439 (36,27) (-1)
  · change directData.mixedMaps[70]!.pairNumbers[27]! = 2439
    rw [mixed_numbers_code070]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (36,27) 0 6 6 2 70
      masks036 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[70]!.signs[27]! = (-1)
    rw [mixed_signs_code070]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code070 :
    ∀ i : Fin ((mixedCoordinates directData).gram 70).dimension,
      MixedRowSound directData (70 : Fin 256) i := by
  apply mixed_rows_of_natural directData 70 28 mixed_dimension_code070
  intro j
  fin_cases j
  · exact mixed_row_code070_index000
  · exact mixed_row_code070_index001
  · exact mixed_row_code070_index002
  · exact mixed_row_code070_index003
  · exact mixed_row_code070_index004
  · exact mixed_row_code070_index005
  · exact mixed_row_code070_index006
  · exact mixed_row_code070_index007
  · exact mixed_row_code070_index008
  · exact mixed_row_code070_index009
  · exact mixed_row_code070_index010
  · exact mixed_row_code070_index011
  · exact mixed_row_code070_index012
  · exact mixed_row_code070_index013
  · exact mixed_row_code070_index014
  · exact mixed_row_code070_index015
  · exact mixed_row_code070_index016
  · exact mixed_row_code070_index017
  · exact mixed_row_code070_index018
  · exact mixed_row_code070_index019
  · exact mixed_row_code070_index020
  · exact mixed_row_code070_index021
  · exact mixed_row_code070_index022
  · exact mixed_row_code070_index023
  · exact mixed_row_code070_index024
  · exact mixed_row_code070_index025
  · exact mixed_row_code070_index026
  · exact mixed_row_code070_index027

end PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data
