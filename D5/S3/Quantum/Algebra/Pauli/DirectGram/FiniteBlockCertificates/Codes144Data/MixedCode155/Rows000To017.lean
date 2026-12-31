/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/MixedCode155/Rows000To017
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite mixed_rows_code155 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/MixedCode155/Rows000To017.mixed_rows_code155
   digest: Exact mixed_rows_code155 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes144Data.Code155Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code155_index000 :
    MixedNaturalRow directData (155 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 155 0 188 (2,54) 1
  · change directData.mixedMaps[155]!.pairNumbers[0]! = 188
    rw [mixed_numbers_code155]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (2,54) 8 8 3 1 155
      masks002 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[155]!.signs[0]! = 1
    rw [mixed_signs_code155]
    decide
  · exact Or.inl rfl

theorem mixed_row_code155_index001 :
    MixedNaturalRow directData (155 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 155 1 1121 (16,49) 1
  · change directData.mixedMaps[155]!.pairNumbers[1]! = 1121
    rw [mixed_numbers_code155]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (16,49) 2 0 9 9 155
      masks016 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[155]!.signs[1]! = 1
    rw [mixed_signs_code155]
    decide
  · exact Or.inl rfl

theorem mixed_row_code155_index002 :
    MixedNaturalRow directData (155 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 155 2 1253 (18,47) 1
  · change directData.mixedMaps[155]!.pairNumbers[2]! = 1253
    rw [mixed_numbers_code155]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (18,47) 10 8 1 1 155
      masks018 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[155]!.signs[2]! = 1
    rw [mixed_signs_code155]
    decide
  · exact Or.inl rfl

theorem mixed_row_code155_index003 :
    MixedNaturalRow directData (155 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 155 3 1189 (17,50) (-1)
  · change directData.mixedMaps[155]!.pairNumbers[3]! = 1189
    rw [mixed_numbers_code155]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (17,50) 10 0 1 9 155
      masks017 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[155]!.signs[3]! = (-1)
    rw [mixed_signs_code155]
    decide
  · exact Or.inr rfl

theorem mixed_row_code155_index004 :
    MixedNaturalRow directData (155 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 155 4 1321 (19,48) (-1)
  · change directData.mixedMaps[155]!.pairNumbers[4]! = 1321
    rw [mixed_numbers_code155]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (19,48) 2 8 9 1 155
      masks019 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[155]!.signs[4]! = (-1)
    rw [mixed_signs_code155]
    decide
  · exact Or.inr rfl

theorem mixed_row_code155_index005 :
    MixedNaturalRow directData (155 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 155 5 1731 (25,56) 1
  · change directData.mixedMaps[155]!.pairNumbers[5]! = 1731
    rw [mixed_numbers_code155]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (25,56) 10 10 1 3 155
      masks025 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[155]!.signs[5]! = 1
    rw [mixed_signs_code155]
    decide
  · exact Or.inl rfl

theorem mixed_row_code155_index006 :
    MixedNaturalRow directData (155 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 155 6 2199 (32,55) 1
  · change directData.mixedMaps[155]!.pairNumbers[6]! = 2199
    rw [mixed_numbers_code155]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (32,55) 8 10 3 3 155
      masks032 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[155]!.signs[6]! = 1
    rw [mixed_signs_code155]
    decide
  · exact Or.inl rfl

theorem mixed_row_code155_index007 :
    MixedNaturalRow directData (155 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 155 7 3167 (47,18) 1
  · change directData.mixedMaps[155]!.pairNumbers[7]! = 3167
    rw [mixed_numbers_code155]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (47,18) 1 1 10 8 155
      masks047 masks018 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[155]!.signs[7]! = 1
    rw [mixed_signs_code155]
    decide
  · exact Or.inl rfl

theorem mixed_row_code155_index008 :
    MixedNaturalRow directData (155 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 155 8 3299 (49,16) 1
  · change directData.mixedMaps[155]!.pairNumbers[8]! = 3299
    rw [mixed_numbers_code155]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (49,16) 9 9 2 0 155
      masks049 masks016 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[155]!.signs[8]! = 1
    rw [mixed_signs_code155]
    decide
  · exact Or.inl rfl

theorem mixed_row_code155_index009 :
    MixedNaturalRow directData (155 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 155 9 3235 (48,19) (-1)
  · change directData.mixedMaps[155]!.pairNumbers[9]! = 3235
    rw [mixed_numbers_code155]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (48,19) 9 1 2 8 155
      masks048 masks019 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[155]!.signs[9]! = (-1)
    rw [mixed_signs_code155]
    decide
  · exact Or.inr rfl

theorem mixed_row_code155_index010 :
    MixedNaturalRow directData (155 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 155 10 3367 (50,17) (-1)
  · change directData.mixedMaps[155]!.pairNumbers[10]! = 3367
    rw [mixed_numbers_code155]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (50,17) 1 9 10 0 155
      masks050 masks017 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[155]!.signs[10]! = (-1)
    rw [mixed_signs_code155]
    decide
  · exact Or.inr rfl

theorem mixed_row_code155_index011 :
    MixedNaturalRow directData (155 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 155 11 3620 (54,2) 1
  · change directData.mixedMaps[155]!.pairNumbers[11]! = 3620
    rw [mixed_numbers_code155]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (54,2) 3 1 8 8 155
      masks054 masks002 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[155]!.signs[11]! = 1
    rw [mixed_signs_code155]
    decide
  · exact Or.inl rfl

theorem mixed_row_code155_index012 :
    MixedNaturalRow directData (155 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 155 12 3717 (55,32) 1
  · change directData.mixedMaps[155]!.pairNumbers[12]! = 3717
    rw [mixed_numbers_code155]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (55,32) 3 3 8 10 155
      masks055 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[155]!.signs[12]! = 1
    rw [mixed_signs_code155]
    decide
  · exact Or.inl rfl

theorem mixed_row_code155_index013 :
    MixedNaturalRow directData (155 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 155 13 3777 (56,25) 1
  · change directData.mixedMaps[155]!.pairNumbers[13]! = 3777
    rw [mixed_numbers_code155]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (56,25) 1 3 10 10 155
      masks056 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[155]!.signs[13]! = 1
    rw [mixed_signs_code155]
    decide
  · exact Or.inl rfl

theorem mixed_row_code155_index014 :
    MixedNaturalRow directData (155 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 155 14 2677 (39,64) (-1)
  · change directData.mixedMaps[155]!.pairNumbers[14]! = 2677
    rw [mixed_numbers_code155]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (39,64) 9 8 2 1 155
      masks039 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[155]!.signs[14]! = (-1)
    rw [mixed_signs_code155]
    decide
  · exact Or.inr rfl

theorem mixed_row_code155_index015 :
    MixedNaturalRow directData (155 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 155 15 3007 (44,59) (-1)
  · change directData.mixedMaps[155]!.pairNumbers[15]! = 3007
    rw [mixed_numbers_code155]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (44,59) 3 0 8 9 155
      masks044 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[155]!.signs[15]! = (-1)
    rw [mixed_signs_code155]
    decide
  · exact Or.inr rfl

theorem mixed_row_code155_index016 :
    MixedNaturalRow directData (155 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 155 16 3997 (59,44) (-1)
  · change directData.mixedMaps[155]!.pairNumbers[16]! = 3997
    rw [mixed_numbers_code155]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (59,44) 8 9 3 0 155
      masks059 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[155]!.signs[16]! = (-1)
    rw [mixed_signs_code155]
    decide
  · exact Or.inr rfl

theorem mixed_row_code155_index017 :
    MixedNaturalRow directData (155 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 155 17 4327 (64,39) (-1)
  · change directData.mixedMaps[155]!.pairNumbers[17]! = 4327
    rw [mixed_numbers_code155]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (64,39) 2 1 9 8 155
      masks064 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[155]!.signs[17]! = (-1)
    rw [mixed_signs_code155]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code155 :
    ∀ i : Fin ((mixedCoordinates directData).gram 155).dimension,
      MixedRowSound directData (155 : Fin 256) i := by
  apply mixed_rows_of_natural directData 155 18 mixed_dimension_code155
  intro j
  fin_cases j
  · exact mixed_row_code155_index000
  · exact mixed_row_code155_index001
  · exact mixed_row_code155_index002
  · exact mixed_row_code155_index003
  · exact mixed_row_code155_index004
  · exact mixed_row_code155_index005
  · exact mixed_row_code155_index006
  · exact mixed_row_code155_index007
  · exact mixed_row_code155_index008
  · exact mixed_row_code155_index009
  · exact mixed_row_code155_index010
  · exact mixed_row_code155_index011
  · exact mixed_row_code155_index012
  · exact mixed_row_code155_index013
  · exact mixed_row_code155_index014
  · exact mixed_row_code155_index015
  · exact mixed_row_code155_index016
  · exact mixed_row_code155_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data
