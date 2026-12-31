/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/MixedCode092/Rows000To017
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite mixed_rows_code092 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/MixedCode092/Rows000To017.mixed_rows_code092
   digest: Exact mixed_rows_code092 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes080Data.Code092Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code092_index000 :
    MixedNaturalRow directData (92 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 92 0 129 (1,62) 1
  · change directData.mixedMaps[92]!.pairNumbers[0]! = 129
    rw [mixed_numbers_code092]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (1,62) 8 0 4 5 92
      masks001 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[92]!.signs[0]! = 1
    rw [mixed_signs_code092]
    decide
  · exact Or.inl rfl

theorem mixed_row_code092_index001 :
    MixedNaturalRow directData (92 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 92 1 594 (8,58) 1
  · change directData.mixedMaps[92]!.pairNumbers[1]! = 594
    rw [mixed_numbers_code092]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (8,58) 4 4 8 1 92
      masks008 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[92]!.signs[1]! = 1
    rw [mixed_signs_code092]
    decide
  · exact Or.inl rfl

theorem mixed_row_code092_index002 :
    MixedNaturalRow directData (92 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 92 2 660 (9,57) 1
  · change directData.mixedMaps[92]!.pairNumbers[2]! = 660
    rw [mixed_numbers_code092]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (9,57) 12 4 0 1 92
      masks009 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[92]!.signs[2]! = 1
    rw [mixed_signs_code092]
    decide
  · exact Or.inl rfl

theorem mixed_row_code092_index003 :
    MixedNaturalRow directData (92 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 92 3 730 (10,60) 1
  · change directData.mixedMaps[92]!.pairNumbers[3]! = 730
    rw [mixed_numbers_code092]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (10,60) 12 12 0 9 92
      masks010 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[92]!.signs[3]! = 1
    rw [mixed_signs_code092]
    decide
  · exact Or.inl rfl

theorem mixed_row_code092_index004 :
    MixedNaturalRow directData (92 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 92 4 796 (11,59) 1
  · change directData.mixedMaps[92]!.pairNumbers[4]! = 796
    rw [mixed_numbers_code092]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (11,59) 4 12 8 9 92
      masks011 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[92]!.signs[4]! = 1
    rw [mixed_signs_code092]
    decide
  · exact Or.inl rfl

theorem mixed_row_code092_index005 :
    MixedNaturalRow directData (92 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 92 5 398 (5,63) (-1)
  · change directData.mixedMaps[92]!.pairNumbers[5]! = 398
    rw [mixed_numbers_code092]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (5,63) 12 0 0 5 92
      masks005 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[92]!.signs[5]! = (-1)
    rw [mixed_signs_code092]
    decide
  · exact Or.inr rfl

theorem mixed_row_code092_index006 :
    MixedNaturalRow directData (92 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 92 6 932 (13,61) (-1)
  · change directData.mixedMaps[92]!.pairNumbers[6]! = 932
    rw [mixed_numbers_code092]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (13,61) 8 4 4 1 92
      masks013 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[92]!.signs[6]! = (-1)
    rw [mixed_signs_code092]
    decide
  · exact Or.inr rfl

theorem mixed_row_code092_index007 :
    MixedNaturalRow directData (92 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 92 7 3828 (57,9) 1
  · change directData.mixedMaps[92]!.pairNumbers[7]! = 3828
    rw [mixed_numbers_code092]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (57,9) 0 1 12 4 92
      masks057 masks009 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[92]!.signs[7]! = 1
    rw [mixed_signs_code092]
    decide
  · exact Or.inl rfl

theorem mixed_row_code092_index008 :
    MixedNaturalRow directData (92 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 92 8 3894 (58,8) 1
  · change directData.mixedMaps[92]!.pairNumbers[8]! = 3894
    rw [mixed_numbers_code092]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (58,8) 8 1 4 4 92
      masks058 masks008 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[92]!.signs[8]! = 1
    rw [mixed_signs_code092]
    decide
  · exact Or.inl rfl

theorem mixed_row_code092_index009 :
    MixedNaturalRow directData (92 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 92 9 3964 (59,11) 1
  · change directData.mixedMaps[92]!.pairNumbers[9]! = 3964
    rw [mixed_numbers_code092]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (59,11) 8 9 4 12 92
      masks059 masks011 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[92]!.signs[9]! = 1
    rw [mixed_signs_code092]
    decide
  · exact Or.inl rfl

theorem mixed_row_code092_index010 :
    MixedNaturalRow directData (92 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 92 10 4030 (60,10) 1
  · change directData.mixedMaps[92]!.pairNumbers[10]! = 4030
    rw [mixed_numbers_code092]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (60,10) 0 9 12 12 92
      masks060 masks010 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[92]!.signs[10]! = 1
    rw [mixed_signs_code092]
    decide
  · exact Or.inl rfl

theorem mixed_row_code092_index011 :
    MixedNaturalRow directData (92 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 92 11 4155 (62,1) 1
  · change directData.mixedMaps[92]!.pairNumbers[11]! = 4155
    rw [mixed_numbers_code092]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (62,1) 4 5 8 0 92
      masks062 masks001 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[92]!.signs[11]! = 1
    rw [mixed_signs_code092]
    decide
  · exact Or.inl rfl

theorem mixed_row_code092_index012 :
    MixedNaturalRow directData (92 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 92 12 4100 (61,13) (-1)
  · change directData.mixedMaps[92]!.pairNumbers[12]! = 4100
    rw [mixed_numbers_code092]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (61,13) 4 1 8 4 92
      masks061 masks013 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[92]!.signs[12]! = (-1)
    rw [mixed_signs_code092]
    decide
  · exact Or.inr rfl

theorem mixed_row_code092_index013 :
    MixedNaturalRow directData (92 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 92 13 4226 (63,5) (-1)
  · change directData.mixedMaps[92]!.pairNumbers[13]! = 4226
    rw [mixed_numbers_code092]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (63,5) 0 5 12 0 92
      masks063 masks005 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[92]!.signs[13]! = (-1)
    rw [mixed_signs_code092]
    decide
  · exact Or.inr rfl

theorem mixed_row_code092_index014 :
    MixedNaturalRow directData (92 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 92 14 3258 (48,42) (-1)
  · change directData.mixedMaps[92]!.pairNumbers[14]! = 3258
    rw [mixed_numbers_code092]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (48,42) 9 1 5 4 92
      masks048 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[92]!.signs[14]! = (-1)
    rw [mixed_signs_code092]
    decide
  · exact Or.inr rfl

theorem mixed_row_code092_index015 :
    MixedNaturalRow directData (92 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 92 15 3522 (52,38) (-1)
  · change directData.mixedMaps[92]!.pairNumbers[15]! = 3522
    rw [mixed_numbers_code092]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (52,38) 5 5 9 0 92
      masks052 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[92]!.signs[15]! = (-1)
    rw [mixed_signs_code092]
    decide
  · exact Or.inr rfl

theorem mixed_row_code092_index016 :
    MixedNaturalRow directData (92 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 92 16 2598 (38,52) (-1)
  · change directData.mixedMaps[92]!.pairNumbers[16]! = 2598
    rw [mixed_numbers_code092]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (38,52) 9 0 5 5 92
      masks038 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[92]!.signs[16]! = (-1)
    rw [mixed_signs_code092]
    decide
  · exact Or.inr rfl

theorem mixed_row_code092_index017 :
    MixedNaturalRow directData (92 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 92 17 2862 (42,48) (-1)
  · change directData.mixedMaps[92]!.pairNumbers[17]! = 2862
    rw [mixed_numbers_code092]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (42,48) 5 4 9 1 92
      masks042 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[92]!.signs[17]! = (-1)
    rw [mixed_signs_code092]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code092 :
    ∀ i : Fin ((mixedCoordinates directData).gram 92).dimension,
      MixedRowSound directData (92 : Fin 256) i := by
  apply mixed_rows_of_natural directData 92 18 mixed_dimension_code092
  intro j
  fin_cases j
  · exact mixed_row_code092_index000
  · exact mixed_row_code092_index001
  · exact mixed_row_code092_index002
  · exact mixed_row_code092_index003
  · exact mixed_row_code092_index004
  · exact mixed_row_code092_index005
  · exact mixed_row_code092_index006
  · exact mixed_row_code092_index007
  · exact mixed_row_code092_index008
  · exact mixed_row_code092_index009
  · exact mixed_row_code092_index010
  · exact mixed_row_code092_index011
  · exact mixed_row_code092_index012
  · exact mixed_row_code092_index013
  · exact mixed_row_code092_index014
  · exact mixed_row_code092_index015
  · exact mixed_row_code092_index016
  · exact mixed_row_code092_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data
