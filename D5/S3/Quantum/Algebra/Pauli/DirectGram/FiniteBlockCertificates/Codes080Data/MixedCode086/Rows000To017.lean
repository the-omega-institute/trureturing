/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/MixedCode086/Rows000To017
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite mixed_rows_code086 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/MixedCode086/Rows000To017.mixed_rows_code086
   digest: Exact mixed_rows_code086 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes080Data.Code086Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code086_index000 :
    MixedNaturalRow directData (86 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 86 0 600 (8,64) 1
  · change directData.mixedMaps[86]!.pairNumbers[0]! = 600
    rw [mixed_numbers_code086]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (8,64) 4 4 2 1 86
      masks008 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[86]!.signs[0]! = 1
    rw [mixed_signs_code086]
    decide
  · exact Or.inl rfl

theorem mixed_row_code086_index001 :
    MixedNaturalRow directData (86 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 86 1 1134 (16,62) 1
  · change directData.mixedMaps[86]!.pairNumbers[1]! = 1134
    rw [mixed_numbers_code086]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (16,62) 2 0 4 5 86
      masks016 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[86]!.signs[1]! = 1
    rw [mixed_signs_code086]
    decide
  · exact Or.inl rfl

theorem mixed_row_code086_index002 :
    MixedNaturalRow directData (86 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 86 2 1464 (21,57) 1
  · change directData.mixedMaps[86]!.pairNumbers[2]! = 1464
    rw [mixed_numbers_code086]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (21,57) 6 4 0 1 86
      masks021 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[86]!.signs[2]! = 1
    rw [mixed_signs_code086]
    decide
  · exact Or.inl rfl

theorem mixed_row_code086_index003 :
    MixedNaturalRow directData (86 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 86 3 1403 (20,63) (-1)
  · change directData.mixedMaps[86]!.pairNumbers[3]! = 1403
    rw [mixed_numbers_code086]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (20,63) 6 0 0 5 86
      masks020 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[86]!.signs[3]! = (-1)
    rw [mixed_signs_code086]
    decide
  · exact Or.inr rfl

theorem mixed_row_code086_index004 :
    MixedNaturalRow directData (86 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 86 4 1535 (22,61) (-1)
  · change directData.mixedMaps[86]!.pairNumbers[4]! = 1535
    rw [mixed_numbers_code086]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (22,61) 2 4 4 1 86
      masks022 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[86]!.signs[4]! = (-1)
    rw [mixed_signs_code086]
    decide
  · exact Or.inr rfl

theorem mixed_row_code086_index005 :
    MixedNaturalRow directData (86 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 86 5 1942 (28,66) 1
  · change directData.mixedMaps[86]!.pairNumbers[5]! = 1942
    rw [mixed_numbers_code086]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (28,66) 6 6 0 3 86
      masks028 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[86]!.signs[5]! = 1
    rw [mixed_signs_code086]
    decide
  · exact Or.inl rfl

theorem mixed_row_code086_index006 :
    MixedNaturalRow directData (86 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 86 6 2410 (35,65) 1
  · change directData.mixedMaps[86]!.pairNumbers[6]! = 2410
    rw [mixed_numbers_code086]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (35,65) 4 6 2 3 86
      masks035 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[86]!.signs[6]! = 1
    rw [mixed_signs_code086]
    decide
  · exact Or.inl rfl

theorem mixed_row_code086_index007 :
    MixedNaturalRow directData (86 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 86 7 3840 (57,21) 1
  · change directData.mixedMaps[86]!.pairNumbers[7]! = 3840
    rw [mixed_numbers_code086]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (57,21) 0 1 6 4 86
      masks057 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[86]!.signs[7]! = 1
    rw [mixed_signs_code086]
    decide
  · exact Or.inl rfl

theorem mixed_row_code086_index008 :
    MixedNaturalRow directData (86 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 86 8 4170 (62,16) 1
  · change directData.mixedMaps[86]!.pairNumbers[8]! = 4170
    rw [mixed_numbers_code086]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (62,16) 4 5 2 0 86
      masks062 masks016 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[86]!.signs[8]! = 1
    rw [mixed_signs_code086]
    decide
  · exact Or.inl rfl

theorem mixed_row_code086_index009 :
    MixedNaturalRow directData (86 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 86 9 4109 (61,22) (-1)
  · change directData.mixedMaps[86]!.pairNumbers[9]! = 4109
    rw [mixed_numbers_code086]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (61,22) 4 1 2 4 86
      masks061 masks022 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[86]!.signs[9]! = (-1)
    rw [mixed_signs_code086]
    decide
  · exact Or.inr rfl

theorem mixed_row_code086_index010 :
    MixedNaturalRow directData (86 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 86 10 4241 (63,20) (-1)
  · change directData.mixedMaps[86]!.pairNumbers[10]! = 4241
    rw [mixed_numbers_code086]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (63,20) 0 5 6 0 86
      masks063 masks020 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[86]!.signs[10]! = (-1)
    rw [mixed_signs_code086]
    decide
  · exact Or.inr rfl

theorem mixed_row_code086_index011 :
    MixedNaturalRow directData (86 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 86 11 4296 (64,8) 1
  · change directData.mixedMaps[86]!.pairNumbers[11]! = 4296
    rw [mixed_numbers_code086]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (64,8) 2 1 4 4 86
      masks064 masks008 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[86]!.signs[11]! = 1
    rw [mixed_signs_code086]
    decide
  · exact Or.inl rfl

theorem mixed_row_code086_index012 :
    MixedNaturalRow directData (86 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 86 12 4390 (65,35) 1
  · change directData.mixedMaps[86]!.pairNumbers[12]! = 4390
    rw [mixed_numbers_code086]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (65,35) 2 3 4 6 86
      masks065 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[86]!.signs[12]! = 1
    rw [mixed_signs_code086]
    decide
  · exact Or.inl rfl

theorem mixed_row_code086_index013 :
    MixedNaturalRow directData (86 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 86 13 4450 (66,28) 1
  · change directData.mixedMaps[86]!.pairNumbers[13]! = 4450
    rw [mixed_numbers_code086]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (66,28) 0 3 6 6 86
      masks066 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[86]!.signs[13]! = 1
    rw [mixed_signs_code086]
    decide
  · exact Or.inl rfl

theorem mixed_row_code086_index014 :
    MixedNaturalRow directData (86 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 86 14 3528 (52,44) (-1)
  · change directData.mixedMaps[86]!.pairNumbers[14]! = 3528
    rw [mixed_numbers_code086]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (52,44) 5 5 3 0 86
      masks052 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[86]!.signs[14]! = (-1)
    rw [mixed_signs_code086]
    decide
  · exact Or.inr rfl

theorem mixed_row_code086_index015 :
    MixedNaturalRow directData (86 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 86 15 3660 (54,42) (-1)
  · change directData.mixedMaps[86]!.pairNumbers[15]! = 3660
    rw [mixed_numbers_code086]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (54,42) 3 1 5 4 86
      masks054 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[86]!.signs[15]! = (-1)
    rw [mixed_signs_code086]
    decide
  · exact Or.inr rfl

theorem mixed_row_code086_index016 :
    MixedNaturalRow directData (86 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 86 16 2868 (42,54) (-1)
  · change directData.mixedMaps[86]!.pairNumbers[16]! = 2868
    rw [mixed_numbers_code086]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (42,54) 5 4 3 1 86
      masks042 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[86]!.signs[16]! = (-1)
    rw [mixed_signs_code086]
    decide
  · exact Or.inr rfl

theorem mixed_row_code086_index017 :
    MixedNaturalRow directData (86 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 86 17 3000 (44,52) (-1)
  · change directData.mixedMaps[86]!.pairNumbers[17]! = 3000
    rw [mixed_numbers_code086]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (44,52) 3 0 5 5 86
      masks044 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[86]!.signs[17]! = (-1)
    rw [mixed_signs_code086]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code086 :
    ∀ i : Fin ((mixedCoordinates directData).gram 86).dimension,
      MixedRowSound directData (86 : Fin 256) i := by
  apply mixed_rows_of_natural directData 86 18 mixed_dimension_code086
  intro j
  fin_cases j
  · exact mixed_row_code086_index000
  · exact mixed_row_code086_index001
  · exact mixed_row_code086_index002
  · exact mixed_row_code086_index003
  · exact mixed_row_code086_index004
  · exact mixed_row_code086_index005
  · exact mixed_row_code086_index006
  · exact mixed_row_code086_index007
  · exact mixed_row_code086_index008
  · exact mixed_row_code086_index009
  · exact mixed_row_code086_index010
  · exact mixed_row_code086_index011
  · exact mixed_row_code086_index012
  · exact mixed_row_code086_index013
  · exact mixed_row_code086_index014
  · exact mixed_row_code086_index015
  · exact mixed_row_code086_index016
  · exact mixed_row_code086_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data
