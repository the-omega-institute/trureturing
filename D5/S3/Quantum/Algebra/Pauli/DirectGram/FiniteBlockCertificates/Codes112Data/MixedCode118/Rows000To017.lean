/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/MixedCode118/Rows000To017
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite mixed_rows_code118 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/MixedCode118/Rows000To017.mixed_rows_code118
   digest: Exact mixed_rows_code118 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes112Data.Code118Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code118_index000 :
    MixedNaturalRow directData (118 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 118 0 601 (8,65) 1
  · change directData.mixedMaps[118]!.pairNumbers[0]! = 601
    rw [mixed_numbers_code118]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (8,65) 4 4 2 3 118
      masks008 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[118]!.signs[0]! = 1
    rw [mixed_signs_code118]
    decide
  · exact Or.inl rfl

theorem mixed_row_code118_index001 :
    MixedNaturalRow directData (118 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 118 1 1603 (23,62) 1
  · change directData.mixedMaps[118]!.pairNumbers[1]! = 1603
    rw [mixed_numbers_code118]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (23,62) 2 2 4 5 118
      masks023 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[118]!.signs[1]! = 1
    rw [mixed_signs_code118]
    decide
  · exact Or.inl rfl

theorem mixed_row_code118_index002 :
    MixedNaturalRow directData (118 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 118 2 1933 (28,57) 1
  · change directData.mixedMaps[118]!.pairNumbers[2]! = 1933
    rw [mixed_numbers_code118]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (28,57) 6 6 0 1 118
      masks028 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[118]!.signs[2]! = 1
    rw [mixed_signs_code118]
    decide
  · exact Or.inl rfl

theorem mixed_row_code118_index003 :
    MixedNaturalRow directData (118 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 118 3 1872 (27,63) (-1)
  · change directData.mixedMaps[118]!.pairNumbers[3]! = 1872
    rw [mixed_numbers_code118]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (27,63) 6 2 0 5 118
      masks027 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[118]!.signs[3]! = (-1)
    rw [mixed_signs_code118]
    decide
  · exact Or.inr rfl

theorem mixed_row_code118_index004 :
    MixedNaturalRow directData (118 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 118 4 2004 (29,61) (-1)
  · change directData.mixedMaps[118]!.pairNumbers[4]! = 2004
    rw [mixed_numbers_code118]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (29,61) 2 6 4 1 118
      masks029 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[118]!.signs[4]! = (-1)
    rw [mixed_signs_code118]
    decide
  · exact Or.inr rfl

theorem mixed_row_code118_index005 :
    MixedNaturalRow directData (118 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 118 5 1473 (21,66) (-1)
  · change directData.mixedMaps[118]!.pairNumbers[5]! = 1473
    rw [mixed_numbers_code118]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (21,66) 6 4 0 3 118
      masks021 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[118]!.signs[5]! = (-1)
    rw [mixed_signs_code118]
    decide
  · exact Or.inr rfl

theorem mixed_row_code118_index006 :
    MixedNaturalRow directData (118 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 118 6 2409 (35,64) (-1)
  · change directData.mixedMaps[118]!.pairNumbers[6]! = 2409
    rw [mixed_numbers_code118]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (35,64) 4 6 2 1 118
      masks035 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[118]!.signs[6]! = (-1)
    rw [mixed_signs_code118]
    decide
  · exact Or.inr rfl

theorem mixed_row_code118_index007 :
    MixedNaturalRow directData (118 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 118 7 3847 (57,28) 1
  · change directData.mixedMaps[118]!.pairNumbers[7]! = 3847
    rw [mixed_numbers_code118]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (57,28) 0 1 6 6 118
      masks057 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[118]!.signs[7]! = 1
    rw [mixed_signs_code118]
    decide
  · exact Or.inl rfl

theorem mixed_row_code118_index008 :
    MixedNaturalRow directData (118 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 118 8 4177 (62,23) 1
  · change directData.mixedMaps[118]!.pairNumbers[8]! = 4177
    rw [mixed_numbers_code118]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (62,23) 4 5 2 2 118
      masks062 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[118]!.signs[8]! = 1
    rw [mixed_signs_code118]
    decide
  · exact Or.inl rfl

theorem mixed_row_code118_index009 :
    MixedNaturalRow directData (118 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 118 9 4116 (61,29) (-1)
  · change directData.mixedMaps[118]!.pairNumbers[9]! = 4116
    rw [mixed_numbers_code118]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (61,29) 4 1 2 6 118
      masks061 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[118]!.signs[9]! = (-1)
    rw [mixed_signs_code118]
    decide
  · exact Or.inr rfl

theorem mixed_row_code118_index010 :
    MixedNaturalRow directData (118 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 118 10 4248 (63,27) (-1)
  · change directData.mixedMaps[118]!.pairNumbers[10]! = 4248
    rw [mixed_numbers_code118]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (63,27) 0 5 6 2 118
      masks063 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[118]!.signs[10]! = (-1)
    rw [mixed_signs_code118]
    decide
  · exact Or.inr rfl

theorem mixed_row_code118_index011 :
    MixedNaturalRow directData (118 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 118 11 4363 (65,8) 1
  · change directData.mixedMaps[118]!.pairNumbers[11]! = 4363
    rw [mixed_numbers_code118]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (65,8) 2 3 4 4 118
      masks065 masks008 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[118]!.signs[11]! = 1
    rw [mixed_signs_code118]
    decide
  · exact Or.inl rfl

theorem mixed_row_code118_index012 :
    MixedNaturalRow directData (118 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 118 12 4323 (64,35) (-1)
  · change directData.mixedMaps[118]!.pairNumbers[12]! = 4323
    rw [mixed_numbers_code118]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (64,35) 2 1 4 6 118
      masks064 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[118]!.signs[12]! = (-1)
    rw [mixed_signs_code118]
    decide
  · exact Or.inr rfl

theorem mixed_row_code118_index013 :
    MixedNaturalRow directData (118 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 118 13 4443 (66,21) (-1)
  · change directData.mixedMaps[118]!.pairNumbers[13]! = 4443
    rw [mixed_numbers_code118]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (66,21) 0 3 6 4 118
      masks066 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[118]!.signs[13]! = (-1)
    rw [mixed_signs_code118]
    decide
  · exact Or.inr rfl

theorem mixed_row_code118_index014 :
    MixedNaturalRow directData (118 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 118 14 3529 (52,45) (-1)
  · change directData.mixedMaps[118]!.pairNumbers[14]! = 3529
    rw [mixed_numbers_code118]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (52,45) 5 5 3 2 118
      masks052 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[118]!.signs[14]! = (-1)
    rw [mixed_signs_code118]
    decide
  · exact Or.inr rfl

theorem mixed_row_code118_index015 :
    MixedNaturalRow directData (118 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 118 15 3727 (55,42) (-1)
  · change directData.mixedMaps[118]!.pairNumbers[15]! = 3727
    rw [mixed_numbers_code118]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (55,42) 3 3 5 4 118
      masks055 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[118]!.signs[15]! = (-1)
    rw [mixed_signs_code118]
    decide
  · exact Or.inr rfl

theorem mixed_row_code118_index016 :
    MixedNaturalRow directData (118 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 118 16 2869 (42,55) (-1)
  · change directData.mixedMaps[118]!.pairNumbers[16]! = 2869
    rw [mixed_numbers_code118]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (42,55) 5 4 3 3 118
      masks042 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[118]!.signs[16]! = (-1)
    rw [mixed_signs_code118]
    decide
  · exact Or.inr rfl

theorem mixed_row_code118_index017 :
    MixedNaturalRow directData (118 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 118 17 3067 (45,52) (-1)
  · change directData.mixedMaps[118]!.pairNumbers[17]! = 3067
    rw [mixed_numbers_code118]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (45,52) 3 2 5 5 118
      masks045 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[118]!.signs[17]! = (-1)
    rw [mixed_signs_code118]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code118 :
    ∀ i : Fin ((mixedCoordinates directData).gram 118).dimension,
      MixedRowSound directData (118 : Fin 256) i := by
  apply mixed_rows_of_natural directData 118 18 mixed_dimension_code118
  intro j
  fin_cases j
  · exact mixed_row_code118_index000
  · exact mixed_row_code118_index001
  · exact mixed_row_code118_index002
  · exact mixed_row_code118_index003
  · exact mixed_row_code118_index004
  · exact mixed_row_code118_index005
  · exact mixed_row_code118_index006
  · exact mixed_row_code118_index007
  · exact mixed_row_code118_index008
  · exact mixed_row_code118_index009
  · exact mixed_row_code118_index010
  · exact mixed_row_code118_index011
  · exact mixed_row_code118_index012
  · exact mixed_row_code118_index013
  · exact mixed_row_code118_index014
  · exact mixed_row_code118_index015
  · exact mixed_row_code118_index016
  · exact mixed_row_code118_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data
