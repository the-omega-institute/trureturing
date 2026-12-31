/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/MixedCode022/Rows000To017
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite mixed_rows_code022 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/MixedCode022/Rows000To017.mixed_rows_code022
   digest: Exact mixed_rows_code022 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes016Data.Code022Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code022_index000 :
    MixedNaturalRow directData (22 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 22 0 332 (4,64) 1
  · change directData.mixedMaps[22]!.pairNumbers[0]! = 332
    rw [mixed_numbers_code022]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (4,64) 4 0 2 1 22
      masks004 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[22]!.signs[0]! = 1
    rw [mixed_signs_code022]
    decide
  · exact Or.inl rfl

theorem mixed_row_code022_index001 :
    MixedNaturalRow directData (22 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 22 1 1133 (16,61) 1
  · change directData.mixedMaps[22]!.pairNumbers[1]! = 1133
    rw [mixed_numbers_code022]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (16,61) 2 0 4 1 22
      masks016 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[22]!.signs[1]! = 1
    rw [mixed_signs_code022]
    decide
  · exact Or.inl rfl

theorem mixed_row_code022_index002 :
    MixedNaturalRow directData (22 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 22 2 1397 (20,57) 1
  · change directData.mixedMaps[22]!.pairNumbers[2]! = 1397
    rw [mixed_numbers_code022]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (20,57) 6 0 0 1 22
      masks020 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[22]!.signs[2]! = 1
    rw [mixed_signs_code022]
    decide
  · exact Or.inl rfl

theorem mixed_row_code022_index003 :
    MixedNaturalRow directData (22 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 22 3 1470 (21,63) 1
  · change directData.mixedMaps[22]!.pairNumbers[3]! = 1470
    rw [mixed_numbers_code022]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (21,63) 6 4 0 5 22
      masks021 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[22]!.signs[3]! = 1
    rw [mixed_signs_code022]
    decide
  · exact Or.inl rfl

theorem mixed_row_code022_index004 :
    MixedNaturalRow directData (22 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 22 4 1536 (22,62) 1
  · change directData.mixedMaps[22]!.pairNumbers[4]! = 1536
    rw [mixed_numbers_code022]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (22,62) 2 4 4 5 22
      masks022 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[22]!.signs[4]! = 1
    rw [mixed_signs_code022]
    decide
  · exact Or.inl rfl

theorem mixed_row_code022_index005 :
    MixedNaturalRow directData (22 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 22 5 1875 (27,66) 1
  · change directData.mixedMaps[22]!.pairNumbers[5]! = 1875
    rw [mixed_numbers_code022]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (27,66) 6 2 0 3 22
      masks027 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[22]!.signs[5]! = 1
    rw [mixed_signs_code022]
    decide
  · exact Or.inl rfl

theorem mixed_row_code022_index006 :
    MixedNaturalRow directData (22 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 22 6 2343 (34,65) 1
  · change directData.mixedMaps[22]!.pairNumbers[6]! = 2343
    rw [mixed_numbers_code022]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (34,65) 4 2 2 3 22
      masks034 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[22]!.signs[6]! = 1
    rw [mixed_signs_code022]
    decide
  · exact Or.inl rfl

theorem mixed_row_code022_index007 :
    MixedNaturalRow directData (22 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 22 7 3839 (57,20) 1
  · change directData.mixedMaps[22]!.pairNumbers[7]! = 3839
    rw [mixed_numbers_code022]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (57,20) 0 1 6 0 22
      masks057 masks020 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[22]!.signs[7]! = 1
    rw [mixed_signs_code022]
    decide
  · exact Or.inl rfl

theorem mixed_row_code022_index008 :
    MixedNaturalRow directData (22 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 22 8 4103 (61,16) 1
  · change directData.mixedMaps[22]!.pairNumbers[8]! = 4103
    rw [mixed_numbers_code022]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (61,16) 4 1 2 0 22
      masks061 masks016 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[22]!.signs[8]! = 1
    rw [mixed_signs_code022]
    decide
  · exact Or.inl rfl

theorem mixed_row_code022_index009 :
    MixedNaturalRow directData (22 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 22 9 4176 (62,22) 1
  · change directData.mixedMaps[22]!.pairNumbers[9]! = 4176
    rw [mixed_numbers_code022]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (62,22) 4 5 2 4 22
      masks062 masks022 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[22]!.signs[9]! = 1
    rw [mixed_signs_code022]
    decide
  · exact Or.inl rfl

theorem mixed_row_code022_index010 :
    MixedNaturalRow directData (22 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 22 10 4242 (63,21) 1
  · change directData.mixedMaps[22]!.pairNumbers[10]! = 4242
    rw [mixed_numbers_code022]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (63,21) 0 5 6 4 22
      masks063 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[22]!.signs[10]! = 1
    rw [mixed_signs_code022]
    decide
  · exact Or.inl rfl

theorem mixed_row_code022_index011 :
    MixedNaturalRow directData (22 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 22 11 4292 (64,4) 1
  · change directData.mixedMaps[22]!.pairNumbers[11]! = 4292
    rw [mixed_numbers_code022]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (64,4) 2 1 4 0 22
      masks064 masks004 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[22]!.signs[11]! = 1
    rw [mixed_signs_code022]
    decide
  · exact Or.inl rfl

theorem mixed_row_code022_index012 :
    MixedNaturalRow directData (22 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 22 12 4389 (65,34) 1
  · change directData.mixedMaps[22]!.pairNumbers[12]! = 4389
    rw [mixed_numbers_code022]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (65,34) 2 3 4 2 22
      masks065 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[22]!.signs[12]! = 1
    rw [mixed_signs_code022]
    decide
  · exact Or.inl rfl

theorem mixed_row_code022_index013 :
    MixedNaturalRow directData (22 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 22 13 4449 (66,27) 1
  · change directData.mixedMaps[22]!.pairNumbers[13]! = 4449
    rw [mixed_numbers_code022]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (66,27) 0 3 6 2 22
      masks066 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[22]!.signs[13]! = 1
    rw [mixed_signs_code022]
    decide
  · exact Or.inl rfl

theorem mixed_row_code022_index014 :
    MixedNaturalRow directData (22 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 22 14 3461 (51,44) (-1)
  · change directData.mixedMaps[22]!.pairNumbers[14]! = 3461
    rw [mixed_numbers_code022]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (51,44) 5 1 3 0 22
      masks051 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[22]!.signs[14]! = (-1)
    rw [mixed_signs_code022]
    decide
  · exact Or.inr rfl

theorem mixed_row_code022_index015 :
    MixedNaturalRow directData (22 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 22 15 3659 (54,41) (-1)
  · change directData.mixedMaps[22]!.pairNumbers[15]! = 3659
    rw [mixed_numbers_code022]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (54,41) 3 1 5 0 22
      masks054 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[22]!.signs[15]! = (-1)
    rw [mixed_signs_code022]
    decide
  · exact Or.inr rfl

theorem mixed_row_code022_index016 :
    MixedNaturalRow directData (22 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 22 16 2801 (41,54) (-1)
  · change directData.mixedMaps[22]!.pairNumbers[16]! = 2801
    rw [mixed_numbers_code022]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (41,54) 5 0 3 1 22
      masks041 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[22]!.signs[16]! = (-1)
    rw [mixed_signs_code022]
    decide
  · exact Or.inr rfl

theorem mixed_row_code022_index017 :
    MixedNaturalRow directData (22 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 22 17 2999 (44,51) (-1)
  · change directData.mixedMaps[22]!.pairNumbers[17]! = 2999
    rw [mixed_numbers_code022]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (44,51) 3 0 5 1 22
      masks044 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[22]!.signs[17]! = (-1)
    rw [mixed_signs_code022]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code022 :
    ∀ i : Fin ((mixedCoordinates directData).gram 22).dimension,
      MixedRowSound directData (22 : Fin 256) i := by
  apply mixed_rows_of_natural directData 22 18 mixed_dimension_code022
  intro j
  fin_cases j
  · exact mixed_row_code022_index000
  · exact mixed_row_code022_index001
  · exact mixed_row_code022_index002
  · exact mixed_row_code022_index003
  · exact mixed_row_code022_index004
  · exact mixed_row_code022_index005
  · exact mixed_row_code022_index006
  · exact mixed_row_code022_index007
  · exact mixed_row_code022_index008
  · exact mixed_row_code022_index009
  · exact mixed_row_code022_index010
  · exact mixed_row_code022_index011
  · exact mixed_row_code022_index012
  · exact mixed_row_code022_index013
  · exact mixed_row_code022_index014
  · exact mixed_row_code022_index015
  · exact mixed_row_code022_index016
  · exact mixed_row_code022_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data
