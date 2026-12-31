/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/MixedCode154/Rows000To017
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite mixed_rows_code154 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/MixedCode154/Rows000To017.mixed_rows_code154
   digest: Exact mixed_rows_code154 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes144Data.Code154Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code154_index000 :
    MixedNaturalRow directData (154 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 154 0 198 (2,64) 1
  · change directData.mixedMaps[154]!.pairNumbers[0]! = 198
    rw [mixed_numbers_code154]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (2,64) 8 8 2 1 154
      masks002 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[154]!.signs[0]! = 1
    rw [mixed_signs_code154]
    decide
  · exact Or.inl rfl

theorem mixed_row_code154_index001 :
    MixedNaturalRow directData (154 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 154 1 1131 (16,59) 1
  · change directData.mixedMaps[154]!.pairNumbers[1]! = 1131
    rw [mixed_numbers_code154]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (16,59) 2 0 8 9 154
      masks016 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[154]!.signs[1]! = 1
    rw [mixed_signs_code154]
    decide
  · exact Or.inl rfl

theorem mixed_row_code154_index002 :
    MixedNaturalRow directData (154 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 154 2 1263 (18,57) 1
  · change directData.mixedMaps[154]!.pairNumbers[2]! = 1263
    rw [mixed_numbers_code154]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (18,57) 10 8 0 1 154
      masks018 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[154]!.signs[2]! = 1
    rw [mixed_signs_code154]
    decide
  · exact Or.inl rfl

theorem mixed_row_code154_index003 :
    MixedNaturalRow directData (154 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 154 3 1199 (17,60) (-1)
  · change directData.mixedMaps[154]!.pairNumbers[3]! = 1199
    rw [mixed_numbers_code154]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (17,60) 10 0 0 9 154
      masks017 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[154]!.signs[3]! = (-1)
    rw [mixed_signs_code154]
    decide
  · exact Or.inr rfl

theorem mixed_row_code154_index004 :
    MixedNaturalRow directData (154 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 154 4 1331 (19,58) (-1)
  · change directData.mixedMaps[154]!.pairNumbers[4]! = 1331
    rw [mixed_numbers_code154]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (19,58) 2 8 8 1 154
      masks019 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[154]!.signs[4]! = (-1)
    rw [mixed_signs_code154]
    decide
  · exact Or.inr rfl

theorem mixed_row_code154_index005 :
    MixedNaturalRow directData (154 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 154 5 1741 (25,66) 1
  · change directData.mixedMaps[154]!.pairNumbers[5]! = 1741
    rw [mixed_numbers_code154]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (25,66) 10 10 0 3 154
      masks025 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[154]!.signs[5]! = 1
    rw [mixed_signs_code154]
    decide
  · exact Or.inl rfl

theorem mixed_row_code154_index006 :
    MixedNaturalRow directData (154 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 154 6 2209 (32,65) 1
  · change directData.mixedMaps[154]!.pairNumbers[6]! = 2209
    rw [mixed_numbers_code154]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (32,65) 8 10 2 3 154
      masks032 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[154]!.signs[6]! = 1
    rw [mixed_signs_code154]
    decide
  · exact Or.inl rfl

theorem mixed_row_code154_index007 :
    MixedNaturalRow directData (154 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 154 7 3837 (57,18) 1
  · change directData.mixedMaps[154]!.pairNumbers[7]! = 3837
    rw [mixed_numbers_code154]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (57,18) 0 1 10 8 154
      masks057 masks018 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[154]!.signs[7]! = 1
    rw [mixed_signs_code154]
    decide
  · exact Or.inl rfl

theorem mixed_row_code154_index008 :
    MixedNaturalRow directData (154 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 154 8 3969 (59,16) 1
  · change directData.mixedMaps[154]!.pairNumbers[8]! = 3969
    rw [mixed_numbers_code154]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (59,16) 8 9 2 0 154
      masks059 masks016 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[154]!.signs[8]! = 1
    rw [mixed_signs_code154]
    decide
  · exact Or.inl rfl

theorem mixed_row_code154_index009 :
    MixedNaturalRow directData (154 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 154 9 3905 (58,19) (-1)
  · change directData.mixedMaps[154]!.pairNumbers[9]! = 3905
    rw [mixed_numbers_code154]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (58,19) 8 1 2 8 154
      masks058 masks019 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[154]!.signs[9]! = (-1)
    rw [mixed_signs_code154]
    decide
  · exact Or.inr rfl

theorem mixed_row_code154_index010 :
    MixedNaturalRow directData (154 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 154 10 4037 (60,17) (-1)
  · change directData.mixedMaps[154]!.pairNumbers[10]! = 4037
    rw [mixed_numbers_code154]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (60,17) 0 9 10 0 154
      masks060 masks017 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[154]!.signs[10]! = (-1)
    rw [mixed_signs_code154]
    decide
  · exact Or.inr rfl

theorem mixed_row_code154_index011 :
    MixedNaturalRow directData (154 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 154 11 4290 (64,2) 1
  · change directData.mixedMaps[154]!.pairNumbers[11]! = 4290
    rw [mixed_numbers_code154]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (64,2) 2 1 8 8 154
      masks064 masks002 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[154]!.signs[11]! = 1
    rw [mixed_signs_code154]
    decide
  · exact Or.inl rfl

theorem mixed_row_code154_index012 :
    MixedNaturalRow directData (154 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 154 12 4387 (65,32) 1
  · change directData.mixedMaps[154]!.pairNumbers[12]! = 4387
    rw [mixed_numbers_code154]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (65,32) 2 3 8 10 154
      masks065 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[154]!.signs[12]! = 1
    rw [mixed_signs_code154]
    decide
  · exact Or.inl rfl

theorem mixed_row_code154_index013 :
    MixedNaturalRow directData (154 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 154 13 4447 (66,25) 1
  · change directData.mixedMaps[154]!.pairNumbers[13]! = 4447
    rw [mixed_numbers_code154]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (66,25) 0 3 10 10 154
      masks066 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[154]!.signs[13]! = 1
    rw [mixed_signs_code154]
    decide
  · exact Or.inl rfl

theorem mixed_row_code154_index014 :
    MixedNaturalRow directData (154 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 154 14 3327 (49,44) (-1)
  · change directData.mixedMaps[154]!.pairNumbers[14]! = 3327
    rw [mixed_numbers_code154]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (49,44) 9 9 3 0 154
      masks049 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[154]!.signs[14]! = (-1)
    rw [mixed_signs_code154]
    decide
  · exact Or.inr rfl

theorem mixed_row_code154_index015 :
    MixedNaturalRow directData (154 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 154 15 3657 (54,39) (-1)
  · change directData.mixedMaps[154]!.pairNumbers[15]! = 3657
    rw [mixed_numbers_code154]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (54,39) 3 1 9 8 154
      masks054 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[154]!.signs[15]! = (-1)
    rw [mixed_signs_code154]
    decide
  · exact Or.inr rfl

theorem mixed_row_code154_index016 :
    MixedNaturalRow directData (154 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 154 16 2667 (39,54) (-1)
  · change directData.mixedMaps[154]!.pairNumbers[16]! = 2667
    rw [mixed_numbers_code154]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (39,54) 9 8 3 1 154
      masks039 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[154]!.signs[16]! = (-1)
    rw [mixed_signs_code154]
    decide
  · exact Or.inr rfl

theorem mixed_row_code154_index017 :
    MixedNaturalRow directData (154 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 154 17 2997 (44,49) (-1)
  · change directData.mixedMaps[154]!.pairNumbers[17]! = 2997
    rw [mixed_numbers_code154]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (44,49) 3 0 9 9 154
      masks044 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[154]!.signs[17]! = (-1)
    rw [mixed_signs_code154]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code154 :
    ∀ i : Fin ((mixedCoordinates directData).gram 154).dimension,
      MixedRowSound directData (154 : Fin 256) i := by
  apply mixed_rows_of_natural directData 154 18 mixed_dimension_code154
  intro j
  fin_cases j
  · exact mixed_row_code154_index000
  · exact mixed_row_code154_index001
  · exact mixed_row_code154_index002
  · exact mixed_row_code154_index003
  · exact mixed_row_code154_index004
  · exact mixed_row_code154_index005
  · exact mixed_row_code154_index006
  · exact mixed_row_code154_index007
  · exact mixed_row_code154_index008
  · exact mixed_row_code154_index009
  · exact mixed_row_code154_index010
  · exact mixed_row_code154_index011
  · exact mixed_row_code154_index012
  · exact mixed_row_code154_index013
  · exact mixed_row_code154_index014
  · exact mixed_row_code154_index015
  · exact mixed_row_code154_index016
  · exact mixed_row_code154_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data
