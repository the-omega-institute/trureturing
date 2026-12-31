/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/MixedCode169/Rows000To017
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite mixed_rows_code169 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/MixedCode169/Rows000To017.mixed_rows_code169
   digest: Exact mixed_rows_code169 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes160Data.Code169Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code169_index000 :
    MixedNaturalRow directData (169 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 169 0 180 (2,46) 1
  · change directData.mixedMaps[169]!.pairNumbers[0]! = 180
    rw [mixed_numbers_code169]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (2,46) 8 8 1 2 169
      masks002 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[169]!.signs[0]! = 1
    rw [mixed_signs_code169]
    decide
  · exact Or.inl rfl

theorem mixed_row_code169_index001 :
    MixedNaturalRow directData (169 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 169 1 2049 (30,39) 1
  · change directData.mixedMaps[169]!.pairNumbers[1]! = 2049
    rw [mixed_numbers_code169]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (30,39) 0 2 9 8 169
      masks030 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[169]!.signs[1]! = 1
    rw [mixed_signs_code169]
    decide
  · exact Or.inl rfl

theorem mixed_row_code169_index002 :
    MixedNaturalRow directData (169 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 169 2 2181 (32,37) 1
  · change directData.mixedMaps[169]!.pairNumbers[2]! = 2181
    rw [mixed_numbers_code169]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (32,37) 8 10 1 0 169
      masks032 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[169]!.signs[2]! = 1
    rw [mixed_signs_code169]
    decide
  · exact Or.inl rfl

theorem mixed_row_code169_index003 :
    MixedNaturalRow directData (169 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 169 3 2117 (31,40) (-1)
  · change directData.mixedMaps[169]!.pairNumbers[3]! = 2117
    rw [mixed_numbers_code169]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (31,40) 8 2 1 8 169
      masks031 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[169]!.signs[3]! = (-1)
    rw [mixed_signs_code169]
    decide
  · exact Or.inr rfl

theorem mixed_row_code169_index004 :
    MixedNaturalRow directData (169 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 169 4 2249 (33,38) (-1)
  · change directData.mixedMaps[169]!.pairNumbers[4]! = 2249
    rw [mixed_numbers_code169]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (33,38) 0 10 9 0 169
      masks033 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[169]!.signs[4]! = (-1)
    rw [mixed_signs_code169]
    decide
  · exact Or.inr rfl

theorem mixed_row_code169_index005 :
    MixedNaturalRow directData (169 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 169 5 1719 (25,44) (-1)
  · change directData.mixedMaps[169]!.pairNumbers[5]! = 1719
    rw [mixed_numbers_code169]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (25,44) 10 10 3 0 169
      masks025 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[169]!.signs[5]! = (-1)
    rw [mixed_signs_code169]
    decide
  · exact Or.inr rfl

theorem mixed_row_code169_index006 :
    MixedNaturalRow directData (169 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 169 6 1251 (18,45) (-1)
  · change directData.mixedMaps[169]!.pairNumbers[6]! = 1251
    rw [mixed_numbers_code169]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (18,45) 10 8 3 2 169
      masks018 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[169]!.signs[6]! = (-1)
    rw [mixed_signs_code169]
    decide
  · exact Or.inr rfl

theorem mixed_row_code169_index007 :
    MixedNaturalRow directData (169 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 169 7 2511 (37,32) 1
  · change directData.mixedMaps[169]!.pairNumbers[7]! = 2511
    rw [mixed_numbers_code169]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (37,32) 1 0 8 10 169
      masks037 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[169]!.signs[7]! = 1
    rw [mixed_signs_code169]
    decide
  · exact Or.inl rfl

theorem mixed_row_code169_index008 :
    MixedNaturalRow directData (169 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 169 8 2643 (39,30) 1
  · change directData.mixedMaps[169]!.pairNumbers[8]! = 2643
    rw [mixed_numbers_code169]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (39,30) 9 8 0 2 169
      masks039 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[169]!.signs[8]! = 1
    rw [mixed_signs_code169]
    decide
  · exact Or.inl rfl

theorem mixed_row_code169_index009 :
    MixedNaturalRow directData (169 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 169 9 2579 (38,33) (-1)
  · change directData.mixedMaps[169]!.pairNumbers[9]! = 2579
    rw [mixed_numbers_code169]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (38,33) 9 0 0 10 169
      masks038 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[169]!.signs[9]! = (-1)
    rw [mixed_signs_code169]
    decide
  · exact Or.inr rfl

theorem mixed_row_code169_index010 :
    MixedNaturalRow directData (169 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 169 10 2711 (40,31) (-1)
  · change directData.mixedMaps[169]!.pairNumbers[10]! = 2711
    rw [mixed_numbers_code169]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (40,31) 1 8 8 2 169
      masks040 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[169]!.signs[10]! = (-1)
    rw [mixed_signs_code169]
    decide
  · exact Or.inr rfl

theorem mixed_row_code169_index011 :
    MixedNaturalRow directData (169 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 169 11 3084 (46,2) 1
  · change directData.mixedMaps[169]!.pairNumbers[11]! = 3084
    rw [mixed_numbers_code169]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (46,2) 1 2 8 8 169
      masks046 masks002 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[169]!.signs[11]! = 1
    rw [mixed_signs_code169]
    decide
  · exact Or.inl rfl

theorem mixed_row_code169_index012 :
    MixedNaturalRow directData (169 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 169 12 3033 (45,18) (-1)
  · change directData.mixedMaps[169]!.pairNumbers[12]! = 3033
    rw [mixed_numbers_code169]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (45,18) 3 2 10 8 169
      masks045 masks018 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[169]!.signs[12]! = (-1)
    rw [mixed_signs_code169]
    decide
  · exact Or.inr rfl

theorem mixed_row_code169_index013 :
    MixedNaturalRow directData (169 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 169 13 2973 (44,25) (-1)
  · change directData.mixedMaps[169]!.pairNumbers[13]! = 2973
    rw [mixed_numbers_code169]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (44,25) 3 0 10 10 169
      masks044 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[169]!.signs[13]! = (-1)
    rw [mixed_signs_code169]
    decide
  · exact Or.inr rfl

theorem mixed_row_code169_index014 :
    MixedNaturalRow directData (169 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 169 14 3349 (49,66) 1
  · change directData.mixedMaps[169]!.pairNumbers[14]! = 3349
    rw [mixed_numbers_code169]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (49,66) 9 9 0 3 169
      masks049 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[169]!.signs[14]! = 1
    rw [mixed_signs_code169]
    decide
  · exact Or.inl rfl

theorem mixed_row_code169_index015 :
    MixedNaturalRow directData (169 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 169 15 3811 (56,59) 1
  · change directData.mixedMaps[169]!.pairNumbers[15]! = 3811
    rw [mixed_numbers_code169]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (56,59) 1 3 8 9 169
      masks056 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[169]!.signs[15]! = 1
    rw [mixed_signs_code169]
    decide
  · exact Or.inl rfl

theorem mixed_row_code169_index016 :
    MixedNaturalRow directData (169 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 169 16 4009 (59,56) 1
  · change directData.mixedMaps[169]!.pairNumbers[16]! = 4009
    rw [mixed_numbers_code169]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (59,56) 8 9 1 3 169
      masks059 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[169]!.signs[16]! = 1
    rw [mixed_signs_code169]
    decide
  · exact Or.inl rfl

theorem mixed_row_code169_index017 :
    MixedNaturalRow directData (169 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 169 17 4471 (66,49) 1
  · change directData.mixedMaps[169]!.pairNumbers[17]! = 4471
    rw [mixed_numbers_code169]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (66,49) 0 3 9 9 169
      masks066 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[169]!.signs[17]! = 1
    rw [mixed_signs_code169]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code169 :
    ∀ i : Fin ((mixedCoordinates directData).gram 169).dimension,
      MixedRowSound directData (169 : Fin 256) i := by
  apply mixed_rows_of_natural directData 169 18 mixed_dimension_code169
  intro j
  fin_cases j
  · exact mixed_row_code169_index000
  · exact mixed_row_code169_index001
  · exact mixed_row_code169_index002
  · exact mixed_row_code169_index003
  · exact mixed_row_code169_index004
  · exact mixed_row_code169_index005
  · exact mixed_row_code169_index006
  · exact mixed_row_code169_index007
  · exact mixed_row_code169_index008
  · exact mixed_row_code169_index009
  · exact mixed_row_code169_index010
  · exact mixed_row_code169_index011
  · exact mixed_row_code169_index012
  · exact mixed_row_code169_index013
  · exact mixed_row_code169_index014
  · exact mixed_row_code169_index015
  · exact mixed_row_code169_index016
  · exact mixed_row_code169_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data
