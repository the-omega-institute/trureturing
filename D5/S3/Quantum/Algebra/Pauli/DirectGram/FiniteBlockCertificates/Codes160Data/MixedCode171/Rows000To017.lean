/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/MixedCode171/Rows000To017
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite mixed_rows_code171 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/MixedCode171/Rows000To017.mixed_rows_code171
   digest: Exact mixed_rows_code171 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes160Data.Code171Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code171_index000 :
    MixedNaturalRow directData (171 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 171 0 179 (2,45) 1
  · change directData.mixedMaps[171]!.pairNumbers[0]! = 179
    rw [mixed_numbers_code171]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (2,45) 8 8 3 2 171
      masks002 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[171]!.signs[0]! = 1
    rw [mixed_signs_code171]
    decide
  · exact Or.inl rfl

theorem mixed_row_code171_index001 :
    MixedNaturalRow directData (171 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 171 1 1580 (23,39) 1
  · change directData.mixedMaps[171]!.pairNumbers[1]! = 1580
    rw [mixed_numbers_code171]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (23,39) 2 2 9 8 171
      masks023 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[171]!.signs[1]! = 1
    rw [mixed_signs_code171]
    decide
  · exact Or.inl rfl

theorem mixed_row_code171_index002 :
    MixedNaturalRow directData (171 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 171 2 1712 (25,37) 1
  · change directData.mixedMaps[171]!.pairNumbers[2]! = 1712
    rw [mixed_numbers_code171]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (25,37) 10 10 1 0 171
      masks025 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[171]!.signs[2]! = 1
    rw [mixed_signs_code171]
    decide
  · exact Or.inl rfl

theorem mixed_row_code171_index003 :
    MixedNaturalRow directData (171 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 171 3 1648 (24,40) (-1)
  · change directData.mixedMaps[171]!.pairNumbers[3]! = 1648
    rw [mixed_numbers_code171]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (24,40) 10 2 1 8 171
      masks024 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[171]!.signs[3]! = (-1)
    rw [mixed_signs_code171]
    decide
  · exact Or.inr rfl

theorem mixed_row_code171_index004 :
    MixedNaturalRow directData (171 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 171 4 1780 (26,38) (-1)
  · change directData.mixedMaps[171]!.pairNumbers[4]! = 1780
    rw [mixed_numbers_code171]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (26,38) 2 10 9 0 171
      masks026 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[171]!.signs[4]! = (-1)
    rw [mixed_signs_code171]
    decide
  · exact Or.inr rfl

theorem mixed_row_code171_index005 :
    MixedNaturalRow directData (171 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 171 5 1252 (18,46) (-1)
  · change directData.mixedMaps[171]!.pairNumbers[5]! = 1252
    rw [mixed_numbers_code171]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (18,46) 10 8 1 2 171
      masks018 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[171]!.signs[5]! = (-1)
    rw [mixed_signs_code171]
    decide
  · exact Or.inr rfl

theorem mixed_row_code171_index006 :
    MixedNaturalRow directData (171 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 171 6 2188 (32,44) (-1)
  · change directData.mixedMaps[171]!.pairNumbers[6]! = 2188
    rw [mixed_numbers_code171]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (32,44) 8 10 3 0 171
      masks032 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[171]!.signs[6]! = (-1)
    rw [mixed_signs_code171]
    decide
  · exact Or.inr rfl

theorem mixed_row_code171_index007 :
    MixedNaturalRow directData (171 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 171 7 2504 (37,25) 1
  · change directData.mixedMaps[171]!.pairNumbers[7]! = 2504
    rw [mixed_numbers_code171]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (37,25) 1 0 10 10 171
      masks037 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[171]!.signs[7]! = 1
    rw [mixed_signs_code171]
    decide
  · exact Or.inl rfl

theorem mixed_row_code171_index008 :
    MixedNaturalRow directData (171 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 171 8 2636 (39,23) 1
  · change directData.mixedMaps[171]!.pairNumbers[8]! = 2636
    rw [mixed_numbers_code171]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (39,23) 9 8 2 2 171
      masks039 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[171]!.signs[8]! = 1
    rw [mixed_signs_code171]
    decide
  · exact Or.inl rfl

theorem mixed_row_code171_index009 :
    MixedNaturalRow directData (171 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 171 9 2572 (38,26) (-1)
  · change directData.mixedMaps[171]!.pairNumbers[9]! = 2572
    rw [mixed_numbers_code171]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (38,26) 9 0 2 10 171
      masks038 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[171]!.signs[9]! = (-1)
    rw [mixed_signs_code171]
    decide
  · exact Or.inr rfl

theorem mixed_row_code171_index010 :
    MixedNaturalRow directData (171 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 171 10 2704 (40,24) (-1)
  · change directData.mixedMaps[171]!.pairNumbers[10]! = 2704
    rw [mixed_numbers_code171]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (40,24) 1 8 10 2 171
      masks040 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[171]!.signs[10]! = (-1)
    rw [mixed_signs_code171]
    decide
  · exact Or.inr rfl

theorem mixed_row_code171_index011 :
    MixedNaturalRow directData (171 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 171 11 3017 (45,2) 1
  · change directData.mixedMaps[171]!.pairNumbers[11]! = 3017
    rw [mixed_numbers_code171]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (45,2) 3 2 8 8 171
      masks045 masks002 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[171]!.signs[11]! = 1
    rw [mixed_signs_code171]
    decide
  · exact Or.inl rfl

theorem mixed_row_code171_index012 :
    MixedNaturalRow directData (171 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 171 12 2980 (44,32) (-1)
  · change directData.mixedMaps[171]!.pairNumbers[12]! = 2980
    rw [mixed_numbers_code171]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (44,32) 3 0 8 10 171
      masks044 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[171]!.signs[12]! = (-1)
    rw [mixed_signs_code171]
    decide
  · exact Or.inr rfl

theorem mixed_row_code171_index013 :
    MixedNaturalRow directData (171 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 171 13 3100 (46,18) (-1)
  · change directData.mixedMaps[171]!.pairNumbers[13]! = 3100
    rw [mixed_numbers_code171]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (46,18) 1 2 10 8 171
      masks046 masks018 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[171]!.signs[13]! = (-1)
    rw [mixed_signs_code171]
    decide
  · exact Or.inr rfl

theorem mixed_row_code171_index014 :
    MixedNaturalRow directData (171 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 171 14 3348 (49,65) 1
  · change directData.mixedMaps[171]!.pairNumbers[14]! = 3348
    rw [mixed_numbers_code171]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (49,65) 9 9 2 3 171
      masks049 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[171]!.signs[14]! = 1
    rw [mixed_signs_code171]
    decide
  · exact Or.inl rfl

theorem mixed_row_code171_index015 :
    MixedNaturalRow directData (171 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 171 15 3744 (55,59) 1
  · change directData.mixedMaps[171]!.pairNumbers[15]! = 3744
    rw [mixed_numbers_code171]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (55,59) 3 3 8 9 171
      masks055 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[171]!.signs[15]! = 1
    rw [mixed_signs_code171]
    decide
  · exact Or.inl rfl

theorem mixed_row_code171_index016 :
    MixedNaturalRow directData (171 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 171 16 4008 (59,55) 1
  · change directData.mixedMaps[171]!.pairNumbers[16]! = 4008
    rw [mixed_numbers_code171]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (59,55) 8 9 3 3 171
      masks059 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[171]!.signs[16]! = 1
    rw [mixed_signs_code171]
    decide
  · exact Or.inl rfl

theorem mixed_row_code171_index017 :
    MixedNaturalRow directData (171 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 171 17 4404 (65,49) 1
  · change directData.mixedMaps[171]!.pairNumbers[17]! = 4404
    rw [mixed_numbers_code171]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (65,49) 2 3 9 9 171
      masks065 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[171]!.signs[17]! = 1
    rw [mixed_signs_code171]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code171 :
    ∀ i : Fin ((mixedCoordinates directData).gram 171).dimension,
      MixedRowSound directData (171 : Fin 256) i := by
  apply mixed_rows_of_natural directData 171 18 mixed_dimension_code171
  intro j
  fin_cases j
  · exact mixed_row_code171_index000
  · exact mixed_row_code171_index001
  · exact mixed_row_code171_index002
  · exact mixed_row_code171_index003
  · exact mixed_row_code171_index004
  · exact mixed_row_code171_index005
  · exact mixed_row_code171_index006
  · exact mixed_row_code171_index007
  · exact mixed_row_code171_index008
  · exact mixed_row_code171_index009
  · exact mixed_row_code171_index010
  · exact mixed_row_code171_index011
  · exact mixed_row_code171_index012
  · exact mixed_row_code171_index013
  · exact mixed_row_code171_index014
  · exact mixed_row_code171_index015
  · exact mixed_row_code171_index016
  · exact mixed_row_code171_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data
