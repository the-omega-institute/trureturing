/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/MixedCode032/Rows000To039
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite mixed_rows_code032 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/MixedCode032/Rows000To039.mixed_rows_code032
   digest: Exact mixed_rows_code032 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes032Data.Code032Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code032_index000 :
    MixedNaturalRow directData (32 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 32 0 30 (0,30) 1
  · change directData.mixedMaps[32]!.pairNumbers[0]! = 30
    rw [mixed_numbers_code032]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (0,30) 0 0 0 2 32
      masks000 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[32]!.signs[0]! = 1
    rw [mixed_signs_code032]
    decide
  · exact Or.inl rfl

theorem mixed_row_code032_index001 :
    MixedNaturalRow directData (32 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 32 1 98 (1,31) 1
  · change directData.mixedMaps[32]!.pairNumbers[1]! = 98
    rw [mixed_numbers_code032]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (1,31) 8 0 8 2 32
      masks001 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[32]!.signs[1]! = 1
    rw [mixed_signs_code032]
    decide
  · exact Or.inl rfl

theorem mixed_row_code032_index002 :
    MixedNaturalRow directData (32 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 32 2 166 (2,32) 1
  · change directData.mixedMaps[32]!.pairNumbers[2]! = 166
    rw [mixed_numbers_code032]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (2,32) 8 8 8 10 32
      masks002 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[32]!.signs[2]! = 1
    rw [mixed_signs_code032]
    decide
  · exact Or.inl rfl

theorem mixed_row_code032_index003 :
    MixedNaturalRow directData (32 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 32 3 234 (3,33) 1
  · change directData.mixedMaps[32]!.pairNumbers[3]! = 234
    rw [mixed_numbers_code032]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (3,33) 0 8 0 10 32
      masks003 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[32]!.signs[3]! = 1
    rw [mixed_signs_code032]
    decide
  · exact Or.inl rfl

theorem mixed_row_code032_index004 :
    MixedNaturalRow directData (32 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 32 4 302 (4,34) 1
  · change directData.mixedMaps[32]!.pairNumbers[4]! = 302
    rw [mixed_numbers_code032]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (4,34) 4 0 4 2 32
      masks004 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[32]!.signs[4]! = 1
    rw [mixed_signs_code032]
    decide
  · exact Or.inl rfl

theorem mixed_row_code032_index005 :
    MixedNaturalRow directData (32 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 32 5 571 (8,35) 1
  · change directData.mixedMaps[32]!.pairNumbers[5]! = 571
    rw [mixed_numbers_code032]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (8,35) 4 4 4 6 32
      masks008 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[32]!.signs[5]! = 1
    rw [mixed_signs_code032]
    decide
  · exact Or.inl rfl

theorem mixed_row_code032_index006 :
    MixedNaturalRow directData (32 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 32 6 840 (12,36) 1
  · change directData.mixedMaps[32]!.pairNumbers[6]! = 840
    rw [mixed_numbers_code032]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (12,36) 0 4 0 6 32
      masks012 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[32]!.signs[6]! = 1
    rw [mixed_signs_code032]
    decide
  · exact Or.inl rfl

theorem mixed_row_code032_index007 :
    MixedNaturalRow directData (32 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 32 7 2525 (37,46) 1
  · change directData.mixedMaps[32]!.pairNumbers[7]! = 2525
    rw [mixed_numbers_code032]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (37,46) 1 0 1 2 32
      masks037 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[32]!.signs[7]! = 1
    rw [mixed_signs_code032]
    decide
  · exact Or.inl rfl

theorem mixed_row_code032_index008 :
    MixedNaturalRow directData (32 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 32 8 3205 (47,56) 1
  · change directData.mixedMaps[32]!.pairNumbers[8]! = 3205
    rw [mixed_numbers_code032]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (47,56) 1 1 1 3 32
      masks047 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[32]!.signs[8]! = 1
    rw [mixed_signs_code032]
    decide
  · exact Or.inl rfl

theorem mixed_row_code032_index009 :
    MixedNaturalRow directData (32 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 32 9 3885 (57,66) 1
  · change directData.mixedMaps[32]!.pairNumbers[9]! = 3885
    rw [mixed_numbers_code032]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (57,66) 0 1 0 3 32
      masks057 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[32]!.signs[9]! = 1
    rw [mixed_signs_code032]
    decide
  · exact Or.inl rfl

theorem mixed_row_code032_index010 :
    MixedNaturalRow directData (32 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 32 10 2010 (30,0) 1
  · change directData.mixedMaps[32]!.pairNumbers[10]! = 2010
    rw [mixed_numbers_code032]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (30,0) 0 2 0 0 32
      masks030 masks000 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[32]!.signs[10]! = 1
    rw [mixed_signs_code032]
    decide
  · exact Or.inl rfl

theorem mixed_row_code032_index011 :
    MixedNaturalRow directData (32 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 32 11 2078 (31,1) 1
  · change directData.mixedMaps[32]!.pairNumbers[11]! = 2078
    rw [mixed_numbers_code032]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (31,1) 8 2 8 0 32
      masks031 masks001 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[32]!.signs[11]! = 1
    rw [mixed_signs_code032]
    decide
  · exact Or.inl rfl

theorem mixed_row_code032_index012 :
    MixedNaturalRow directData (32 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 32 12 2146 (32,2) 1
  · change directData.mixedMaps[32]!.pairNumbers[12]! = 2146
    rw [mixed_numbers_code032]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (32,2) 8 10 8 8 32
      masks032 masks002 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[32]!.signs[12]! = 1
    rw [mixed_signs_code032]
    decide
  · exact Or.inl rfl

theorem mixed_row_code032_index013 :
    MixedNaturalRow directData (32 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 32 13 2214 (33,3) 1
  · change directData.mixedMaps[32]!.pairNumbers[13]! = 2214
    rw [mixed_numbers_code032]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (33,3) 0 10 0 8 32
      masks033 masks003 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[32]!.signs[13]! = 1
    rw [mixed_signs_code032]
    decide
  · exact Or.inl rfl

theorem mixed_row_code032_index014 :
    MixedNaturalRow directData (32 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 32 14 2282 (34,4) 1
  · change directData.mixedMaps[32]!.pairNumbers[14]! = 2282
    rw [mixed_numbers_code032]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (34,4) 4 2 4 0 32
      masks034 masks004 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[32]!.signs[14]! = 1
    rw [mixed_signs_code032]
    decide
  · exact Or.inl rfl

theorem mixed_row_code032_index015 :
    MixedNaturalRow directData (32 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 32 15 2353 (35,8) 1
  · change directData.mixedMaps[32]!.pairNumbers[15]! = 2353
    rw [mixed_numbers_code032]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (35,8) 4 6 4 4 32
      masks035 masks008 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[32]!.signs[15]! = 1
    rw [mixed_signs_code032]
    decide
  · exact Or.inl rfl

theorem mixed_row_code032_index016 :
    MixedNaturalRow directData (32 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 32 16 2424 (36,12) 1
  · change directData.mixedMaps[32]!.pairNumbers[16]! = 2424
    rw [mixed_numbers_code032]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (36,12) 0 6 0 4 32
      masks036 masks012 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[32]!.signs[16]! = 1
    rw [mixed_signs_code032]
    decide
  · exact Or.inl rfl

theorem mixed_row_code032_index017 :
    MixedNaturalRow directData (32 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 32 17 3119 (46,37) 1
  · change directData.mixedMaps[32]!.pairNumbers[17]! = 3119
    rw [mixed_numbers_code032]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (46,37) 1 2 1 0 32
      masks046 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[32]!.signs[17]! = 1
    rw [mixed_signs_code032]
    decide
  · exact Or.inl rfl

theorem mixed_row_code032_index018 :
    MixedNaturalRow directData (32 : Fin 256) 18 := by
  apply mixed_natural_row_of_queries directData 32 18 3799 (56,47) 1
  · change directData.mixedMaps[32]!.pairNumbers[18]! = 3799
    rw [mixed_numbers_code032]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (56,47) 1 3 1 1 32
      masks056 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[32]!.signs[18]! = 1
    rw [mixed_signs_code032]
    decide
  · exact Or.inl rfl

theorem mixed_row_code032_index019 :
    MixedNaturalRow directData (32 : Fin 256) 19 := by
  apply mixed_natural_row_of_queries directData 32 19 4479 (66,57) 1
  · change directData.mixedMaps[32]!.pairNumbers[19]! = 4479
    rw [mixed_numbers_code032]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (66,57) 0 3 0 1 32
      masks066 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[32]!.signs[19]! = 1
    rw [mixed_signs_code032]
    decide
  · exact Or.inl rfl

theorem mixed_row_code032_index020 :
    MixedNaturalRow directData (32 : Fin 256) 20 := by
  apply mixed_natural_row_of_queries directData 32 20 1557 (23,16) (-1)
  · change directData.mixedMaps[32]!.pairNumbers[20]! = 1557
    rw [mixed_numbers_code032]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (23,16) 2 2 2 0 32
      masks023 masks016 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[32]!.signs[20]! = (-1)
    rw [mixed_signs_code032]
    decide
  · exact Or.inr rfl

theorem mixed_row_code032_index021 :
    MixedNaturalRow directData (32 : Fin 256) 21 := by
  apply mixed_natural_row_of_queries directData 32 21 1625 (24,17) (-1)
  · change directData.mixedMaps[32]!.pairNumbers[21]! = 1625
    rw [mixed_numbers_code032]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (24,17) 10 2 10 0 32
      masks024 masks017 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[32]!.signs[21]! = (-1)
    rw [mixed_signs_code032]
    decide
  · exact Or.inr rfl

theorem mixed_row_code032_index022 :
    MixedNaturalRow directData (32 : Fin 256) 22 := by
  apply mixed_natural_row_of_queries directData 32 22 1693 (25,18) (-1)
  · change directData.mixedMaps[32]!.pairNumbers[22]! = 1693
    rw [mixed_numbers_code032]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (25,18) 10 10 10 8 32
      masks025 masks018 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[32]!.signs[22]! = (-1)
    rw [mixed_signs_code032]
    decide
  · exact Or.inr rfl

theorem mixed_row_code032_index023 :
    MixedNaturalRow directData (32 : Fin 256) 23 := by
  apply mixed_natural_row_of_queries directData 32 23 1761 (26,19) (-1)
  · change directData.mixedMaps[32]!.pairNumbers[23]! = 1761
    rw [mixed_numbers_code032]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (26,19) 2 10 2 8 32
      masks026 masks019 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[32]!.signs[23]! = (-1)
    rw [mixed_signs_code032]
    decide
  · exact Or.inr rfl

theorem mixed_row_code032_index024 :
    MixedNaturalRow directData (32 : Fin 256) 24 := by
  apply mixed_natural_row_of_queries directData 32 24 1829 (27,20) (-1)
  · change directData.mixedMaps[32]!.pairNumbers[24]! = 1829
    rw [mixed_numbers_code032]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (27,20) 6 2 6 0 32
      masks027 masks020 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[32]!.signs[24]! = (-1)
    rw [mixed_signs_code032]
    decide
  · exact Or.inr rfl

theorem mixed_row_code032_index025 :
    MixedNaturalRow directData (32 : Fin 256) 25 := by
  apply mixed_natural_row_of_queries directData 32 25 1897 (28,21) (-1)
  · change directData.mixedMaps[32]!.pairNumbers[25]! = 1897
    rw [mixed_numbers_code032]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (28,21) 6 6 6 4 32
      masks028 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[32]!.signs[25]! = (-1)
    rw [mixed_signs_code032]
    decide
  · exact Or.inr rfl

theorem mixed_row_code032_index026 :
    MixedNaturalRow directData (32 : Fin 256) 26 := by
  apply mixed_natural_row_of_queries directData 32 26 1965 (29,22) (-1)
  · change directData.mixedMaps[32]!.pairNumbers[26]! = 1965
    rw [mixed_numbers_code032]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (29,22) 2 6 2 4 32
      masks029 masks022 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[32]!.signs[26]! = (-1)
    rw [mixed_signs_code032]
    decide
  · exact Or.inr rfl

theorem mixed_row_code032_index027 :
    MixedNaturalRow directData (32 : Fin 256) 27 := by
  apply mixed_natural_row_of_queries directData 32 27 3059 (45,44) (-1)
  · change directData.mixedMaps[32]!.pairNumbers[27]! = 3059
    rw [mixed_numbers_code032]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (45,44) 3 2 3 0 32
      masks045 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[32]!.signs[27]! = (-1)
    rw [mixed_signs_code032]
    decide
  · exact Or.inr rfl

theorem mixed_row_code032_index028 :
    MixedNaturalRow directData (32 : Fin 256) 28 := by
  apply mixed_natural_row_of_queries directData 32 28 3739 (55,54) (-1)
  · change directData.mixedMaps[32]!.pairNumbers[28]! = 3739
    rw [mixed_numbers_code032]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (55,54) 3 3 3 1 32
      masks055 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[32]!.signs[28]! = (-1)
    rw [mixed_signs_code032]
    decide
  · exact Or.inr rfl

theorem mixed_row_code032_index029 :
    MixedNaturalRow directData (32 : Fin 256) 29 := by
  apply mixed_natural_row_of_queries directData 32 29 4419 (65,64) (-1)
  · change directData.mixedMaps[32]!.pairNumbers[29]! = 4419
    rw [mixed_numbers_code032]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (65,64) 2 3 2 1 32
      masks065 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[32]!.signs[29]! = (-1)
    rw [mixed_signs_code032]
    decide
  · exact Or.inr rfl

theorem mixed_row_code032_index030 :
    MixedNaturalRow directData (32 : Fin 256) 30 := by
  apply mixed_natural_row_of_queries directData 32 30 1095 (16,23) (-1)
  · change directData.mixedMaps[32]!.pairNumbers[30]! = 1095
    rw [mixed_numbers_code032]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (16,23) 2 0 2 2 32
      masks016 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[32]!.signs[30]! = (-1)
    rw [mixed_signs_code032]
    decide
  · exact Or.inr rfl

theorem mixed_row_code032_index031 :
    MixedNaturalRow directData (32 : Fin 256) 31 := by
  apply mixed_natural_row_of_queries directData 32 31 1163 (17,24) (-1)
  · change directData.mixedMaps[32]!.pairNumbers[31]! = 1163
    rw [mixed_numbers_code032]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (17,24) 10 0 10 2 32
      masks017 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[32]!.signs[31]! = (-1)
    rw [mixed_signs_code032]
    decide
  · exact Or.inr rfl

theorem mixed_row_code032_index032 :
    MixedNaturalRow directData (32 : Fin 256) 32 := by
  apply mixed_natural_row_of_queries directData 32 32 1231 (18,25) (-1)
  · change directData.mixedMaps[32]!.pairNumbers[32]! = 1231
    rw [mixed_numbers_code032]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (18,25) 10 8 10 10 32
      masks018 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[32]!.signs[32]! = (-1)
    rw [mixed_signs_code032]
    decide
  · exact Or.inr rfl

theorem mixed_row_code032_index033 :
    MixedNaturalRow directData (32 : Fin 256) 33 := by
  apply mixed_natural_row_of_queries directData 32 33 1299 (19,26) (-1)
  · change directData.mixedMaps[32]!.pairNumbers[33]! = 1299
    rw [mixed_numbers_code032]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (19,26) 2 8 2 10 32
      masks019 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[32]!.signs[33]! = (-1)
    rw [mixed_signs_code032]
    decide
  · exact Or.inr rfl

theorem mixed_row_code032_index034 :
    MixedNaturalRow directData (32 : Fin 256) 34 := by
  apply mixed_natural_row_of_queries directData 32 34 1367 (20,27) (-1)
  · change directData.mixedMaps[32]!.pairNumbers[34]! = 1367
    rw [mixed_numbers_code032]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (20,27) 6 0 6 2 32
      masks020 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[32]!.signs[34]! = (-1)
    rw [mixed_signs_code032]
    decide
  · exact Or.inr rfl

theorem mixed_row_code032_index035 :
    MixedNaturalRow directData (32 : Fin 256) 35 := by
  apply mixed_natural_row_of_queries directData 32 35 1435 (21,28) (-1)
  · change directData.mixedMaps[32]!.pairNumbers[35]! = 1435
    rw [mixed_numbers_code032]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (21,28) 6 4 6 6 32
      masks021 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[32]!.signs[35]! = (-1)
    rw [mixed_signs_code032]
    decide
  · exact Or.inr rfl

theorem mixed_row_code032_index036 :
    MixedNaturalRow directData (32 : Fin 256) 36 := by
  apply mixed_natural_row_of_queries directData 32 36 1503 (22,29) (-1)
  · change directData.mixedMaps[32]!.pairNumbers[36]! = 1503
    rw [mixed_numbers_code032]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (22,29) 2 4 2 6 32
      masks022 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[32]!.signs[36]! = (-1)
    rw [mixed_signs_code032]
    decide
  · exact Or.inr rfl

theorem mixed_row_code032_index037 :
    MixedNaturalRow directData (32 : Fin 256) 37 := by
  apply mixed_natural_row_of_queries directData 32 37 2993 (44,45) (-1)
  · change directData.mixedMaps[32]!.pairNumbers[37]! = 2993
    rw [mixed_numbers_code032]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (44,45) 3 0 3 2 32
      masks044 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[32]!.signs[37]! = (-1)
    rw [mixed_signs_code032]
    decide
  · exact Or.inr rfl

theorem mixed_row_code032_index038 :
    MixedNaturalRow directData (32 : Fin 256) 38 := by
  apply mixed_natural_row_of_queries directData 32 38 3673 (54,55) (-1)
  · change directData.mixedMaps[32]!.pairNumbers[38]! = 3673
    rw [mixed_numbers_code032]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (54,55) 3 1 3 3 32
      masks054 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[32]!.signs[38]! = (-1)
    rw [mixed_signs_code032]
    decide
  · exact Or.inr rfl

theorem mixed_row_code032_index039 :
    MixedNaturalRow directData (32 : Fin 256) 39 := by
  apply mixed_natural_row_of_queries directData 32 39 4353 (64,65) (-1)
  · change directData.mixedMaps[32]!.pairNumbers[39]! = 4353
    rw [mixed_numbers_code032]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (64,65) 2 1 2 3 32
      masks064 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[32]!.signs[39]! = (-1)
    rw [mixed_signs_code032]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code032 :
    ∀ i : Fin ((mixedCoordinates directData).gram 32).dimension,
      MixedRowSound directData (32 : Fin 256) i := by
  apply mixed_rows_of_natural directData 32 40 mixed_dimension_code032
  intro j
  fin_cases j
  · exact mixed_row_code032_index000
  · exact mixed_row_code032_index001
  · exact mixed_row_code032_index002
  · exact mixed_row_code032_index003
  · exact mixed_row_code032_index004
  · exact mixed_row_code032_index005
  · exact mixed_row_code032_index006
  · exact mixed_row_code032_index007
  · exact mixed_row_code032_index008
  · exact mixed_row_code032_index009
  · exact mixed_row_code032_index010
  · exact mixed_row_code032_index011
  · exact mixed_row_code032_index012
  · exact mixed_row_code032_index013
  · exact mixed_row_code032_index014
  · exact mixed_row_code032_index015
  · exact mixed_row_code032_index016
  · exact mixed_row_code032_index017
  · exact mixed_row_code032_index018
  · exact mixed_row_code032_index019
  · exact mixed_row_code032_index020
  · exact mixed_row_code032_index021
  · exact mixed_row_code032_index022
  · exact mixed_row_code032_index023
  · exact mixed_row_code032_index024
  · exact mixed_row_code032_index025
  · exact mixed_row_code032_index026
  · exact mixed_row_code032_index027
  · exact mixed_row_code032_index028
  · exact mixed_row_code032_index029
  · exact mixed_row_code032_index030
  · exact mixed_row_code032_index031
  · exact mixed_row_code032_index032
  · exact mixed_row_code032_index033
  · exact mixed_row_code032_index034
  · exact mixed_row_code032_index035
  · exact mixed_row_code032_index036
  · exact mixed_row_code032_index037
  · exact mixed_row_code032_index038
  · exact mixed_row_code032_index039

end PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data
