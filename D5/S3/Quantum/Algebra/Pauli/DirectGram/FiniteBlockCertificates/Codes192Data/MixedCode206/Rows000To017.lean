/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/MixedCode206/Rows000To017
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite mixed_rows_code206 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/MixedCode206/Rows000To017.mixed_rows_code206
   digest: Exact mixed_rows_code206 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes192Data.Code206Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code206_index000 :
    MixedNaturalRow directData (206 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 206 0 155 (2,21) 1
  · change directData.mixedMaps[206]!.pairNumbers[0]! = 155
    rw [mixed_numbers_code206]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (2,21) 8 8 6 4 206
      masks002 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[206]!.signs[0]! = 1
    rw [mixed_signs_code206]
    decide
  · exact Or.inl rfl

theorem mixed_row_code206_index001 :
    MixedNaturalRow directData (206 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 206 1 554 (8,18) 1
  · change directData.mixedMaps[206]!.pairNumbers[1]! = 554
    rw [mixed_numbers_code206]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (8,18) 4 4 10 8 206
      masks008 masks018 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[206]!.signs[1]! = 1
    rw [mixed_signs_code206]
    decide
  · exact Or.inl rfl

theorem mixed_row_code206_index002 :
    MixedNaturalRow directData (206 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 206 2 686 (10,16) 1
  · change directData.mixedMaps[206]!.pairNumbers[2]! = 686
    rw [mixed_numbers_code206]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (10,16) 12 12 2 0 206
      masks010 masks016 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[206]!.signs[2]! = 1
    rw [mixed_signs_code206]
    decide
  · exact Or.inl rfl

theorem mixed_row_code206_index003 :
    MixedNaturalRow directData (206 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 206 3 622 (9,19) (-1)
  · change directData.mixedMaps[206]!.pairNumbers[3]! = 622
    rw [mixed_numbers_code206]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (9,19) 12 4 2 8 206
      masks009 masks019 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[206]!.signs[3]! = (-1)
    rw [mixed_signs_code206]
    decide
  · exact Or.inr rfl

theorem mixed_row_code206_index004 :
    MixedNaturalRow directData (206 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 206 4 754 (11,17) (-1)
  · change directData.mixedMaps[206]!.pairNumbers[4]! = 754
    rw [mixed_numbers_code206]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (11,17) 4 12 10 0 206
      masks011 masks017 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[206]!.signs[4]! = (-1)
    rw [mixed_signs_code206]
    decide
  · exact Or.inr rfl

theorem mixed_row_code206_index005 :
    MixedNaturalRow directData (206 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 206 5 424 (6,22) (-1)
  · change directData.mixedMaps[206]!.pairNumbers[5]! = 424
    rw [mixed_numbers_code206]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (6,22) 12 8 2 4 206
      masks006 masks022 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[206]!.signs[5]! = (-1)
    rw [mixed_signs_code206]
    decide
  · exact Or.inr rfl

theorem mixed_row_code206_index006 :
    MixedNaturalRow directData (206 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 206 6 958 (14,20) (-1)
  · change directData.mixedMaps[206]!.pairNumbers[6]! = 958
    rw [mixed_numbers_code206]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (14,20) 8 12 6 0 206
      masks014 masks020 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[206]!.signs[6]! = (-1)
    rw [mixed_signs_code206]
    decide
  · exact Or.inr rfl

theorem mixed_row_code206_index007 :
    MixedNaturalRow directData (206 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 206 7 1082 (16,10) 1
  · change directData.mixedMaps[206]!.pairNumbers[7]! = 1082
    rw [mixed_numbers_code206]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (16,10) 2 0 12 12 206
      masks016 masks010 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[206]!.signs[7]! = 1
    rw [mixed_signs_code206]
    decide
  · exact Or.inl rfl

theorem mixed_row_code206_index008 :
    MixedNaturalRow directData (206 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 206 8 1214 (18,8) 1
  · change directData.mixedMaps[206]!.pairNumbers[8]! = 1214
    rw [mixed_numbers_code206]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (18,8) 10 8 4 4 206
      masks018 masks008 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[206]!.signs[8]! = 1
    rw [mixed_signs_code206]
    decide
  · exact Or.inl rfl

theorem mixed_row_code206_index009 :
    MixedNaturalRow directData (206 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 206 9 1150 (17,11) (-1)
  · change directData.mixedMaps[206]!.pairNumbers[9]! = 1150
    rw [mixed_numbers_code206]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (17,11) 10 0 4 12 206
      masks017 masks011 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[206]!.signs[9]! = (-1)
    rw [mixed_signs_code206]
    decide
  · exact Or.inr rfl

theorem mixed_row_code206_index010 :
    MixedNaturalRow directData (206 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 206 10 1282 (19,9) (-1)
  · change directData.mixedMaps[206]!.pairNumbers[10]! = 1282
    rw [mixed_numbers_code206]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (19,9) 2 8 12 4 206
      masks019 masks009 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[206]!.signs[10]! = (-1)
    rw [mixed_signs_code206]
    decide
  · exact Or.inr rfl

theorem mixed_row_code206_index011 :
    MixedNaturalRow directData (206 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 206 11 1409 (21,2) 1
  · change directData.mixedMaps[206]!.pairNumbers[11]! = 1409
    rw [mixed_numbers_code206]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (21,2) 6 4 8 8 206
      masks021 masks002 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[206]!.signs[11]! = 1
    rw [mixed_signs_code206]
    decide
  · exact Or.inl rfl

theorem mixed_row_code206_index012 :
    MixedNaturalRow directData (206 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 206 12 1354 (20,14) (-1)
  · change directData.mixedMaps[206]!.pairNumbers[12]! = 1354
    rw [mixed_numbers_code206]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (20,14) 6 0 8 12 206
      masks020 masks014 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[206]!.signs[12]! = (-1)
    rw [mixed_signs_code206]
    decide
  · exact Or.inr rfl

theorem mixed_row_code206_index013 :
    MixedNaturalRow directData (206 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 206 13 1480 (22,6) (-1)
  · change directData.mixedMaps[206]!.pairNumbers[13]! = 1480
    rw [mixed_numbers_code206]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (22,6) 2 4 12 8 206
      masks022 masks006 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[206]!.signs[13]! = (-1)
    rw [mixed_signs_code206]
    decide
  · exact Or.inr rfl

theorem mixed_row_code206_index014 :
    MixedNaturalRow directData (206 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 206 14 1710 (25,35) 1
  · change directData.mixedMaps[206]!.pairNumbers[14]! = 1710
    rw [mixed_numbers_code206]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (25,35) 10 10 4 6 206
      masks025 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[206]!.signs[14]! = 1
    rw [mixed_signs_code206]
    decide
  · exact Or.inl rfl

theorem mixed_row_code206_index015 :
    MixedNaturalRow directData (206 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 206 15 1908 (28,32) 1
  · change directData.mixedMaps[206]!.pairNumbers[15]! = 1908
    rw [mixed_numbers_code206]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (28,32) 6 6 8 10 206
      masks028 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[206]!.signs[15]! = 1
    rw [mixed_signs_code206]
    decide
  · exact Or.inl rfl

theorem mixed_row_code206_index016 :
    MixedNaturalRow directData (206 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 206 16 2172 (32,28) 1
  · change directData.mixedMaps[206]!.pairNumbers[16]! = 2172
    rw [mixed_numbers_code206]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (32,28) 8 10 6 6 206
      masks032 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[206]!.signs[16]! = 1
    rw [mixed_signs_code206]
    decide
  · exact Or.inl rfl

theorem mixed_row_code206_index017 :
    MixedNaturalRow directData (206 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 206 17 2370 (35,25) 1
  · change directData.mixedMaps[206]!.pairNumbers[17]! = 2370
    rw [mixed_numbers_code206]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (35,25) 4 6 10 10 206
      masks035 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[206]!.signs[17]! = 1
    rw [mixed_signs_code206]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code206 :
    ∀ i : Fin ((mixedCoordinates directData).gram 206).dimension,
      MixedRowSound directData (206 : Fin 256) i := by
  apply mixed_rows_of_natural directData 206 18 mixed_dimension_code206
  intro j
  fin_cases j
  · exact mixed_row_code206_index000
  · exact mixed_row_code206_index001
  · exact mixed_row_code206_index002
  · exact mixed_row_code206_index003
  · exact mixed_row_code206_index004
  · exact mixed_row_code206_index005
  · exact mixed_row_code206_index006
  · exact mixed_row_code206_index007
  · exact mixed_row_code206_index008
  · exact mixed_row_code206_index009
  · exact mixed_row_code206_index010
  · exact mixed_row_code206_index011
  · exact mixed_row_code206_index012
  · exact mixed_row_code206_index013
  · exact mixed_row_code206_index014
  · exact mixed_row_code206_index015
  · exact mixed_row_code206_index016
  · exact mixed_row_code206_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data
