/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/MixedCode042/Rows000To027
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite mixed_rows_code042 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/MixedCode042/Rows000To027.mixed_rows_code042
   digest: Exact mixed_rows_code042 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes032Data.Code042Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code042_index000 :
    MixedNaturalRow directData (42 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 42 0 24 (0,24) 1
  · change directData.mixedMaps[42]!.pairNumbers[0]! = 24
    rw [mixed_numbers_code042]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (0,24) 0 0 10 2 42
      masks000 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[42]!.signs[0]! = 1
    rw [mixed_signs_code042]
    decide
  · exact Or.inl rfl

theorem mixed_row_code042_index001 :
    MixedNaturalRow directData (42 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 42 1 90 (1,23) 1
  · change directData.mixedMaps[42]!.pairNumbers[1]! = 90
    rw [mixed_numbers_code042]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (1,23) 8 0 2 2 42
      masks001 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[42]!.signs[1]! = 1
    rw [mixed_signs_code042]
    decide
  · exact Or.inl rfl

theorem mixed_row_code042_index002 :
    MixedNaturalRow directData (42 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 42 2 362 (5,27) 1
  · change directData.mixedMaps[42]!.pairNumbers[2]! = 362
    rw [mixed_numbers_code042]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (5,27) 12 0 6 2 42
      masks005 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[42]!.signs[2]! = 1
    rw [mixed_signs_code042]
    decide
  · exact Or.inl rfl

theorem mixed_row_code042_index003 :
    MixedNaturalRow directData (42 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 42 3 631 (9,28) 1
  · change directData.mixedMaps[42]!.pairNumbers[3]! = 631
    rw [mixed_numbers_code042]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (9,28) 12 4 6 6 42
      masks009 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[42]!.signs[3]! = 1
    rw [mixed_signs_code042]
    decide
  · exact Or.inl rfl

theorem mixed_row_code042_index004 :
    MixedNaturalRow directData (42 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 42 4 900 (13,29) 1
  · change directData.mixedMaps[42]!.pairNumbers[4]! = 900
    rw [mixed_numbers_code042]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (13,29) 8 4 2 6 42
      masks013 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[42]!.signs[4]! = 1
    rw [mixed_signs_code042]
    decide
  · exact Or.inl rfl

theorem mixed_row_code042_index005 :
    MixedNaturalRow directData (42 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 42 5 2591 (38,45) 1
  · change directData.mixedMaps[42]!.pairNumbers[5]! = 2591
    rw [mixed_numbers_code042]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (38,45) 9 0 3 2 42
      masks038 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[42]!.signs[5]! = 1
    rw [mixed_signs_code042]
    decide
  · exact Or.inl rfl

theorem mixed_row_code042_index006 :
    MixedNaturalRow directData (42 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 42 6 3271 (48,55) 1
  · change directData.mixedMaps[42]!.pairNumbers[6]! = 3271
    rw [mixed_numbers_code042]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (48,55) 9 1 3 3 42
      masks048 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[42]!.signs[6]! = 1
    rw [mixed_signs_code042]
    decide
  · exact Or.inl rfl

theorem mixed_row_code042_index007 :
    MixedNaturalRow directData (42 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 42 7 3951 (58,65) 1
  · change directData.mixedMaps[42]!.pairNumbers[7]! = 3951
    rw [mixed_numbers_code042]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (58,65) 8 1 2 3 42
      masks058 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[42]!.signs[7]! = 1
    rw [mixed_signs_code042]
    decide
  · exact Or.inl rfl

theorem mixed_row_code042_index008 :
    MixedNaturalRow directData (42 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 42 8 160 (2,26) 1
  · change directData.mixedMaps[42]!.pairNumbers[8]! = 160
    rw [mixed_numbers_code042]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (2,26) 8 8 2 10 42
      masks002 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[42]!.signs[8]! = 1
    rw [mixed_signs_code042]
    decide
  · exact Or.inl rfl

theorem mixed_row_code042_index009 :
    MixedNaturalRow directData (42 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 42 9 226 (3,25) 1
  · change directData.mixedMaps[42]!.pairNumbers[9]! = 226
    rw [mixed_numbers_code042]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (3,25) 0 8 10 10 42
      masks003 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[42]!.signs[9]! = 1
    rw [mixed_signs_code042]
    decide
  · exact Or.inl rfl

theorem mixed_row_code042_index010 :
    MixedNaturalRow directData (42 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 42 10 1542 (23,1) 1
  · change directData.mixedMaps[42]!.pairNumbers[10]! = 1542
    rw [mixed_numbers_code042]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (23,1) 2 2 8 0 42
      masks023 masks001 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[42]!.signs[10]! = 1
    rw [mixed_signs_code042]
    decide
  · exact Or.inl rfl

theorem mixed_row_code042_index011 :
    MixedNaturalRow directData (42 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 42 11 1814 (27,5) 1
  · change directData.mixedMaps[42]!.pairNumbers[11]! = 1814
    rw [mixed_numbers_code042]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (27,5) 6 2 12 0 42
      masks027 masks005 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[42]!.signs[11]! = 1
    rw [mixed_signs_code042]
    decide
  · exact Or.inl rfl

theorem mixed_row_code042_index012 :
    MixedNaturalRow directData (42 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 42 12 1885 (28,9) 1
  · change directData.mixedMaps[42]!.pairNumbers[12]! = 1885
    rw [mixed_numbers_code042]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (28,9) 6 6 12 4 42
      masks028 masks009 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[42]!.signs[12]! = 1
    rw [mixed_signs_code042]
    decide
  · exact Or.inl rfl

theorem mixed_row_code042_index013 :
    MixedNaturalRow directData (42 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 42 13 1956 (29,13) 1
  · change directData.mixedMaps[42]!.pairNumbers[13]! = 1956
    rw [mixed_numbers_code042]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (29,13) 2 6 8 4 42
      masks029 masks013 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[42]!.signs[13]! = 1
    rw [mixed_signs_code042]
    decide
  · exact Or.inl rfl

theorem mixed_row_code042_index014 :
    MixedNaturalRow directData (42 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 42 14 3053 (45,38) 1
  · change directData.mixedMaps[42]!.pairNumbers[14]! = 3053
    rw [mixed_numbers_code042]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (45,38) 3 2 9 0 42
      masks045 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[42]!.signs[14]! = 1
    rw [mixed_signs_code042]
    decide
  · exact Or.inl rfl

theorem mixed_row_code042_index015 :
    MixedNaturalRow directData (42 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 42 15 3733 (55,48) 1
  · change directData.mixedMaps[42]!.pairNumbers[15]! = 3733
    rw [mixed_numbers_code042]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (55,48) 3 3 9 1 42
      masks055 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[42]!.signs[15]! = 1
    rw [mixed_signs_code042]
    decide
  · exact Or.inl rfl

theorem mixed_row_code042_index016 :
    MixedNaturalRow directData (42 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 42 16 4413 (65,58) 1
  · change directData.mixedMaps[42]!.pairNumbers[16]! = 4413
    rw [mixed_numbers_code042]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (65,58) 2 3 8 1 42
      masks065 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[42]!.signs[16]! = 1
    rw [mixed_signs_code042]
    decide
  · exact Or.inl rfl

theorem mixed_row_code042_index017 :
    MixedNaturalRow directData (42 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 42 17 1608 (24,0) 1
  · change directData.mixedMaps[42]!.pairNumbers[17]! = 1608
    rw [mixed_numbers_code042]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (24,0) 10 2 0 0 42
      masks024 masks000 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[42]!.signs[17]! = 1
    rw [mixed_signs_code042]
    decide
  · exact Or.inl rfl

theorem mixed_row_code042_index018 :
    MixedNaturalRow directData (42 : Fin 256) 18 := by
  apply mixed_natural_row_of_queries directData 42 18 1678 (25,3) 1
  · change directData.mixedMaps[42]!.pairNumbers[18]! = 1678
    rw [mixed_numbers_code042]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (25,3) 10 10 0 8 42
      masks025 masks003 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[42]!.signs[18]! = 1
    rw [mixed_signs_code042]
    decide
  · exact Or.inl rfl

theorem mixed_row_code042_index019 :
    MixedNaturalRow directData (42 : Fin 256) 19 := by
  apply mixed_natural_row_of_queries directData 42 19 1744 (26,2) 1
  · change directData.mixedMaps[42]!.pairNumbers[19]! = 1744
    rw [mixed_numbers_code042]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (26,2) 2 10 8 8 42
      masks026 masks002 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[42]!.signs[19]! = 1
    rw [mixed_signs_code042]
    decide
  · exact Or.inl rfl

theorem mixed_row_code042_index020 :
    MixedNaturalRow directData (42 : Fin 256) 20 := by
  apply mixed_natural_row_of_queries directData 42 20 1103 (16,31) (-1)
  · change directData.mixedMaps[42]!.pairNumbers[20]! = 1103
    rw [mixed_numbers_code042]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (16,31) 2 0 8 2 42
      masks016 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[42]!.signs[20]! = (-1)
    rw [mixed_signs_code042]
    decide
  · exact Or.inr rfl

theorem mixed_row_code042_index021 :
    MixedNaturalRow directData (42 : Fin 256) 21 := by
  apply mixed_natural_row_of_queries directData 42 21 1169 (17,30) (-1)
  · change directData.mixedMaps[42]!.pairNumbers[21]! = 1169
    rw [mixed_numbers_code042]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (17,30) 10 0 0 2 42
      masks017 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[42]!.signs[21]! = (-1)
    rw [mixed_signs_code042]
    decide
  · exact Or.inr rfl

theorem mixed_row_code042_index022 :
    MixedNaturalRow directData (42 : Fin 256) 22 := by
  apply mixed_natural_row_of_queries directData 42 22 1239 (18,33) (-1)
  · change directData.mixedMaps[42]!.pairNumbers[22]! = 1239
    rw [mixed_numbers_code042]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (18,33) 10 8 0 10 42
      masks018 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[42]!.signs[22]! = (-1)
    rw [mixed_signs_code042]
    decide
  · exact Or.inr rfl

theorem mixed_row_code042_index023 :
    MixedNaturalRow directData (42 : Fin 256) 23 := by
  apply mixed_natural_row_of_queries directData 42 23 1305 (19,32) (-1)
  · change directData.mixedMaps[42]!.pairNumbers[23]! = 1305
    rw [mixed_numbers_code042]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (19,32) 2 8 8 10 42
      masks019 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[42]!.signs[23]! = (-1)
    rw [mixed_signs_code042]
    decide
  · exact Or.inr rfl

theorem mixed_row_code042_index024 :
    MixedNaturalRow directData (42 : Fin 256) 24 := by
  apply mixed_natural_row_of_queries directData 42 24 2027 (30,17) (-1)
  · change directData.mixedMaps[42]!.pairNumbers[24]! = 2027
    rw [mixed_numbers_code042]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (30,17) 0 2 10 0 42
      masks030 masks017 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[42]!.signs[24]! = (-1)
    rw [mixed_signs_code042]
    decide
  · exact Or.inr rfl

theorem mixed_row_code042_index025 :
    MixedNaturalRow directData (42 : Fin 256) 25 := by
  apply mixed_natural_row_of_queries directData 42 25 2093 (31,16) (-1)
  · change directData.mixedMaps[42]!.pairNumbers[25]! = 2093
    rw [mixed_numbers_code042]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (31,16) 8 2 2 0 42
      masks031 masks016 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[42]!.signs[25]! = (-1)
    rw [mixed_signs_code042]
    decide
  · exact Or.inr rfl

theorem mixed_row_code042_index026 :
    MixedNaturalRow directData (42 : Fin 256) 26 := by
  apply mixed_natural_row_of_queries directData 42 26 2163 (32,19) (-1)
  · change directData.mixedMaps[42]!.pairNumbers[26]! = 2163
    rw [mixed_numbers_code042]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (32,19) 8 10 2 8 42
      masks032 masks019 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[42]!.signs[26]! = (-1)
    rw [mixed_signs_code042]
    decide
  · exact Or.inr rfl

theorem mixed_row_code042_index027 :
    MixedNaturalRow directData (42 : Fin 256) 27 := by
  apply mixed_natural_row_of_queries directData 42 27 2229 (33,18) (-1)
  · change directData.mixedMaps[42]!.pairNumbers[27]! = 2229
    rw [mixed_numbers_code042]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (33,18) 0 10 10 8 42
      masks033 masks018 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[42]!.signs[27]! = (-1)
    rw [mixed_signs_code042]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code042 :
    ∀ i : Fin ((mixedCoordinates directData).gram 42).dimension,
      MixedRowSound directData (42 : Fin 256) i := by
  apply mixed_rows_of_natural directData 42 28 mixed_dimension_code042
  intro j
  fin_cases j
  · exact mixed_row_code042_index000
  · exact mixed_row_code042_index001
  · exact mixed_row_code042_index002
  · exact mixed_row_code042_index003
  · exact mixed_row_code042_index004
  · exact mixed_row_code042_index005
  · exact mixed_row_code042_index006
  · exact mixed_row_code042_index007
  · exact mixed_row_code042_index008
  · exact mixed_row_code042_index009
  · exact mixed_row_code042_index010
  · exact mixed_row_code042_index011
  · exact mixed_row_code042_index012
  · exact mixed_row_code042_index013
  · exact mixed_row_code042_index014
  · exact mixed_row_code042_index015
  · exact mixed_row_code042_index016
  · exact mixed_row_code042_index017
  · exact mixed_row_code042_index018
  · exact mixed_row_code042_index019
  · exact mixed_row_code042_index020
  · exact mixed_row_code042_index021
  · exact mixed_row_code042_index022
  · exact mixed_row_code042_index023
  · exact mixed_row_code042_index024
  · exact mixed_row_code042_index025
  · exact mixed_row_code042_index026
  · exact mixed_row_code042_index027

end PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data
