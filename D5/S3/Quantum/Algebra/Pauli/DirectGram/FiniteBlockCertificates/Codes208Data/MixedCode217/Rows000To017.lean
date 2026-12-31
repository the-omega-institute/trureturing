/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/MixedCode217/Rows000To017
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite mixed_rows_code217 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/MixedCode217/Rows000To017.mixed_rows_code217
   digest: Exact mixed_rows_code217 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes208Data.Code217Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code217_index000 :
    MixedNaturalRow directData (217 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 217 0 187 (2,53) 1
  · change directData.mixedMaps[217]!.pairNumbers[0]! = 187
    rw [mixed_numbers_code217]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (2,53) 8 8 1 5 217
      masks002 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[217]!.signs[0]! = 1
    rw [mixed_signs_code217]
    decide
  · exact Or.inl rfl

theorem mixed_row_code217_index001 :
    MixedNaturalRow directData (217 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 217 1 853 (12,49) 1
  · change directData.mixedMaps[217]!.pairNumbers[1]! = 853
    rw [mixed_numbers_code217]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (12,49) 0 4 9 9 217
      masks012 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[217]!.signs[1]! = 1
    rw [mixed_signs_code217]
    decide
  · exact Or.inl rfl

theorem mixed_row_code217_index002 :
    MixedNaturalRow directData (217 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 217 2 985 (14,47) 1
  · change directData.mixedMaps[217]!.pairNumbers[2]! = 985
    rw [mixed_numbers_code217]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (14,47) 8 12 1 1 217
      masks014 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[217]!.signs[2]! = 1
    rw [mixed_signs_code217]
    decide
  · exact Or.inl rfl

theorem mixed_row_code217_index003 :
    MixedNaturalRow directData (217 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 217 3 921 (13,50) (-1)
  · change directData.mixedMaps[217]!.pairNumbers[3]! = 921
    rw [mixed_numbers_code217]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (13,50) 8 4 1 9 217
      masks013 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[217]!.signs[3]! = (-1)
    rw [mixed_signs_code217]
    decide
  · exact Or.inr rfl

theorem mixed_row_code217_index004 :
    MixedNaturalRow directData (217 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 217 4 1053 (15,48) (-1)
  · change directData.mixedMaps[217]!.pairNumbers[4]! = 1053
    rw [mixed_numbers_code217]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (15,48) 0 12 9 1 217
      masks015 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[217]!.signs[4]! = (-1)
    rw [mixed_signs_code217]
    decide
  · exact Or.inr rfl

theorem mixed_row_code217_index005 :
    MixedNaturalRow directData (217 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 217 5 721 (10,51) (-1)
  · change directData.mixedMaps[217]!.pairNumbers[5]! = 721
    rw [mixed_numbers_code217]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (10,51) 12 12 5 1 217
      masks010 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[217]!.signs[5]! = (-1)
    rw [mixed_signs_code217]
    decide
  · exact Or.inr rfl

theorem mixed_row_code217_index006 :
    MixedNaturalRow directData (217 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 217 6 454 (6,52) (-1)
  · change directData.mixedMaps[217]!.pairNumbers[6]! = 454
    rw [mixed_numbers_code217]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (6,52) 12 8 5 5 217
      masks006 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[217]!.signs[6]! = (-1)
    rw [mixed_signs_code217]
    decide
  · exact Or.inr rfl

theorem mixed_row_code217_index007 :
    MixedNaturalRow directData (217 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 217 7 3163 (47,14) 1
  · change directData.mixedMaps[217]!.pairNumbers[7]! = 3163
    rw [mixed_numbers_code217]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (47,14) 1 1 8 12 217
      masks047 masks014 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[217]!.signs[7]! = 1
    rw [mixed_signs_code217]
    decide
  · exact Or.inl rfl

theorem mixed_row_code217_index008 :
    MixedNaturalRow directData (217 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 217 8 3295 (49,12) 1
  · change directData.mixedMaps[217]!.pairNumbers[8]! = 3295
    rw [mixed_numbers_code217]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (49,12) 9 9 0 4 217
      masks049 masks012 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[217]!.signs[8]! = 1
    rw [mixed_signs_code217]
    decide
  · exact Or.inl rfl

theorem mixed_row_code217_index009 :
    MixedNaturalRow directData (217 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 217 9 3231 (48,15) (-1)
  · change directData.mixedMaps[217]!.pairNumbers[9]! = 3231
    rw [mixed_numbers_code217]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (48,15) 9 1 0 12 217
      masks048 masks015 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[217]!.signs[9]! = (-1)
    rw [mixed_signs_code217]
    decide
  · exact Or.inr rfl

theorem mixed_row_code217_index010 :
    MixedNaturalRow directData (217 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 217 10 3363 (50,13) (-1)
  · change directData.mixedMaps[217]!.pairNumbers[10]! = 3363
    rw [mixed_numbers_code217]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (50,13) 1 9 8 4 217
      masks050 masks013 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[217]!.signs[10]! = (-1)
    rw [mixed_signs_code217]
    decide
  · exact Or.inr rfl

theorem mixed_row_code217_index011 :
    MixedNaturalRow directData (217 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 217 11 3553 (53,2) 1
  · change directData.mixedMaps[217]!.pairNumbers[11]! = 3553
    rw [mixed_numbers_code217]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (53,2) 1 5 8 8 217
      masks053 masks002 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[217]!.signs[11]! = 1
    rw [mixed_signs_code217]
    decide
  · exact Or.inl rfl

theorem mixed_row_code217_index012 :
    MixedNaturalRow directData (217 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 217 12 3490 (52,6) (-1)
  · change directData.mixedMaps[217]!.pairNumbers[12]! = 3490
    rw [mixed_numbers_code217]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (52,6) 5 5 12 8 217
      masks052 masks006 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[217]!.signs[12]! = (-1)
    rw [mixed_signs_code217]
    decide
  · exact Or.inr rfl

theorem mixed_row_code217_index013 :
    MixedNaturalRow directData (217 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 217 13 3427 (51,10) (-1)
  · change directData.mixedMaps[217]!.pairNumbers[13]! = 3427
    rw [mixed_numbers_code217]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (51,10) 5 1 12 12 217
      masks051 masks010 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[217]!.signs[13]! = (-1)
    rw [mixed_signs_code217]
    decide
  · exact Or.inr rfl

theorem mixed_row_code217_index014 :
    MixedNaturalRow directData (217 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 217 14 2676 (39,63) (-1)
  · change directData.mixedMaps[217]!.pairNumbers[14]! = 2676
    rw [mixed_numbers_code217]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (39,63) 9 8 0 5 217
      masks039 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[217]!.signs[14]! = (-1)
    rw [mixed_signs_code217]
    decide
  · exact Or.inr rfl

theorem mixed_row_code217_index015 :
    MixedNaturalRow directData (217 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 217 15 2940 (43,59) (-1)
  · change directData.mixedMaps[217]!.pairNumbers[15]! = 2940
    rw [mixed_numbers_code217]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (43,59) 1 4 8 9 217
      masks043 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[217]!.signs[15]! = (-1)
    rw [mixed_signs_code217]
    decide
  · exact Or.inr rfl

theorem mixed_row_code217_index016 :
    MixedNaturalRow directData (217 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 217 16 3996 (59,43) (-1)
  · change directData.mixedMaps[217]!.pairNumbers[16]! = 3996
    rw [mixed_numbers_code217]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (59,43) 8 9 1 4 217
      masks059 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[217]!.signs[16]! = (-1)
    rw [mixed_signs_code217]
    decide
  · exact Or.inr rfl

theorem mixed_row_code217_index017 :
    MixedNaturalRow directData (217 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 217 17 4260 (63,39) (-1)
  · change directData.mixedMaps[217]!.pairNumbers[17]! = 4260
    rw [mixed_numbers_code217]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (63,39) 0 5 9 8 217
      masks063 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[217]!.signs[17]! = (-1)
    rw [mixed_signs_code217]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code217 :
    ∀ i : Fin ((mixedCoordinates directData).gram 217).dimension,
      MixedRowSound directData (217 : Fin 256) i := by
  apply mixed_rows_of_natural directData 217 18 mixed_dimension_code217
  intro j
  fin_cases j
  · exact mixed_row_code217_index000
  · exact mixed_row_code217_index001
  · exact mixed_row_code217_index002
  · exact mixed_row_code217_index003
  · exact mixed_row_code217_index004
  · exact mixed_row_code217_index005
  · exact mixed_row_code217_index006
  · exact mixed_row_code217_index007
  · exact mixed_row_code217_index008
  · exact mixed_row_code217_index009
  · exact mixed_row_code217_index010
  · exact mixed_row_code217_index011
  · exact mixed_row_code217_index012
  · exact mixed_row_code217_index013
  · exact mixed_row_code217_index014
  · exact mixed_row_code217_index015
  · exact mixed_row_code217_index016
  · exact mixed_row_code217_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data
