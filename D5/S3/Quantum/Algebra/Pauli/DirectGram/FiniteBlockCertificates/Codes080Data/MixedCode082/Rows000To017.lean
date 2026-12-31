/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/MixedCode082/Rows000To017
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite mixed_rows_code082 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/MixedCode082/Rows000To017.mixed_rows_code082
   digest: Exact mixed_rows_code082 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes080Data.Code082Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code082_index000 :
    MixedNaturalRow directData (82 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 82 0 868 (12,64) 1
  · change directData.mixedMaps[82]!.pairNumbers[0]! = 868
    rw [mixed_numbers_code082]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (12,64) 0 4 2 1 82
      masks012 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[82]!.signs[0]! = 1
    rw [mixed_signs_code082]
    decide
  · exact Or.inl rfl

theorem mixed_row_code082_index001 :
    MixedNaturalRow directData (82 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 82 1 1135 (16,63) 1
  · change directData.mixedMaps[82]!.pairNumbers[1]! = 1135
    rw [mixed_numbers_code082]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (16,63) 2 0 0 5 82
      masks016 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[82]!.signs[1]! = 1
    rw [mixed_signs_code082]
    decide
  · exact Or.inl rfl

theorem mixed_row_code082_index002 :
    MixedNaturalRow directData (82 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 82 2 1531 (22,57) 1
  · change directData.mixedMaps[82]!.pairNumbers[2]! = 1531
    rw [mixed_numbers_code082]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (22,57) 2 4 0 1 82
      masks022 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[82]!.signs[2]! = 1
    rw [mixed_signs_code082]
    decide
  · exact Or.inl rfl

theorem mixed_row_code082_index003 :
    MixedNaturalRow directData (82 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 82 3 1468 (21,61) (-1)
  · change directData.mixedMaps[82]!.pairNumbers[3]! = 1468
    rw [mixed_numbers_code082]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (21,61) 6 4 4 1 82
      masks021 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[82]!.signs[3]! = (-1)
    rw [mixed_signs_code082]
    decide
  · exact Or.inr rfl

theorem mixed_row_code082_index004 :
    MixedNaturalRow directData (82 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 82 4 1402 (20,62) (-1)
  · change directData.mixedMaps[82]!.pairNumbers[4]! = 1402
    rw [mixed_numbers_code082]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (20,62) 6 0 4 5 82
      masks020 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[82]!.signs[4]! = (-1)
    rw [mixed_signs_code082]
    decide
  · exact Or.inr rfl

theorem mixed_row_code082_index005 :
    MixedNaturalRow directData (82 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 82 5 2009 (29,66) 1
  · change directData.mixedMaps[82]!.pairNumbers[5]! = 2009
    rw [mixed_numbers_code082]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (29,66) 2 6 0 3 82
      masks029 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[82]!.signs[5]! = 1
    rw [mixed_signs_code082]
    decide
  · exact Or.inl rfl

theorem mixed_row_code082_index006 :
    MixedNaturalRow directData (82 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 82 6 2477 (36,65) 1
  · change directData.mixedMaps[82]!.pairNumbers[6]! = 2477
    rw [mixed_numbers_code082]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (36,65) 0 6 2 3 82
      masks036 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[82]!.signs[6]! = 1
    rw [mixed_signs_code082]
    decide
  · exact Or.inl rfl

theorem mixed_row_code082_index007 :
    MixedNaturalRow directData (82 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 82 7 3841 (57,22) 1
  · change directData.mixedMaps[82]!.pairNumbers[7]! = 3841
    rw [mixed_numbers_code082]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (57,22) 0 1 2 4 82
      masks057 masks022 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[82]!.signs[7]! = 1
    rw [mixed_signs_code082]
    decide
  · exact Or.inl rfl

theorem mixed_row_code082_index008 :
    MixedNaturalRow directData (82 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 82 8 4237 (63,16) 1
  · change directData.mixedMaps[82]!.pairNumbers[8]! = 4237
    rw [mixed_numbers_code082]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (63,16) 0 5 2 0 82
      masks063 masks016 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[82]!.signs[8]! = 1
    rw [mixed_signs_code082]
    decide
  · exact Or.inl rfl

theorem mixed_row_code082_index009 :
    MixedNaturalRow directData (82 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 82 9 4174 (62,20) (-1)
  · change directData.mixedMaps[82]!.pairNumbers[9]! = 4174
    rw [mixed_numbers_code082]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (62,20) 4 5 6 0 82
      masks062 masks020 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[82]!.signs[9]! = (-1)
    rw [mixed_signs_code082]
    decide
  · exact Or.inr rfl

theorem mixed_row_code082_index010 :
    MixedNaturalRow directData (82 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 82 10 4108 (61,21) (-1)
  · change directData.mixedMaps[82]!.pairNumbers[10]! = 4108
    rw [mixed_numbers_code082]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (61,21) 4 1 6 4 82
      masks061 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[82]!.signs[10]! = (-1)
    rw [mixed_signs_code082]
    decide
  · exact Or.inr rfl

theorem mixed_row_code082_index011 :
    MixedNaturalRow directData (82 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 82 11 4300 (64,12) 1
  · change directData.mixedMaps[82]!.pairNumbers[11]! = 4300
    rw [mixed_numbers_code082]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (64,12) 2 1 0 4 82
      masks064 masks012 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[82]!.signs[11]! = 1
    rw [mixed_signs_code082]
    decide
  · exact Or.inl rfl

theorem mixed_row_code082_index012 :
    MixedNaturalRow directData (82 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 82 12 4391 (65,36) 1
  · change directData.mixedMaps[82]!.pairNumbers[12]! = 4391
    rw [mixed_numbers_code082]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (65,36) 2 3 0 6 82
      masks065 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[82]!.signs[12]! = 1
    rw [mixed_signs_code082]
    decide
  · exact Or.inl rfl

theorem mixed_row_code082_index013 :
    MixedNaturalRow directData (82 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 82 13 4451 (66,29) 1
  · change directData.mixedMaps[82]!.pairNumbers[13]! = 4451
    rw [mixed_numbers_code082]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (66,29) 0 3 2 6 82
      masks066 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[82]!.signs[13]! = 1
    rw [mixed_signs_code082]
    decide
  · exact Or.inl rfl

theorem mixed_row_code082_index014 :
    MixedNaturalRow directData (82 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 82 14 3595 (53,44) (-1)
  · change directData.mixedMaps[82]!.pairNumbers[14]! = 3595
    rw [mixed_numbers_code082]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (53,44) 1 5 3 0 82
      masks053 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[82]!.signs[14]! = (-1)
    rw [mixed_signs_code082]
    decide
  · exact Or.inr rfl

theorem mixed_row_code082_index015 :
    MixedNaturalRow directData (82 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 82 15 3661 (54,43) (-1)
  · change directData.mixedMaps[82]!.pairNumbers[15]! = 3661
    rw [mixed_numbers_code082]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (54,43) 3 1 1 4 82
      masks054 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[82]!.signs[15]! = (-1)
    rw [mixed_signs_code082]
    decide
  · exact Or.inr rfl

theorem mixed_row_code082_index016 :
    MixedNaturalRow directData (82 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 82 16 2935 (43,54) (-1)
  · change directData.mixedMaps[82]!.pairNumbers[16]! = 2935
    rw [mixed_numbers_code082]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (43,54) 1 4 3 1 82
      masks043 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[82]!.signs[16]! = (-1)
    rw [mixed_signs_code082]
    decide
  · exact Or.inr rfl

theorem mixed_row_code082_index017 :
    MixedNaturalRow directData (82 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 82 17 3001 (44,53) (-1)
  · change directData.mixedMaps[82]!.pairNumbers[17]! = 3001
    rw [mixed_numbers_code082]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (44,53) 3 0 1 5 82
      masks044 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[82]!.signs[17]! = (-1)
    rw [mixed_signs_code082]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code082 :
    ∀ i : Fin ((mixedCoordinates directData).gram 82).dimension,
      MixedRowSound directData (82 : Fin 256) i := by
  apply mixed_rows_of_natural directData 82 18 mixed_dimension_code082
  intro j
  fin_cases j
  · exact mixed_row_code082_index000
  · exact mixed_row_code082_index001
  · exact mixed_row_code082_index002
  · exact mixed_row_code082_index003
  · exact mixed_row_code082_index004
  · exact mixed_row_code082_index005
  · exact mixed_row_code082_index006
  · exact mixed_row_code082_index007
  · exact mixed_row_code082_index008
  · exact mixed_row_code082_index009
  · exact mixed_row_code082_index010
  · exact mixed_row_code082_index011
  · exact mixed_row_code082_index012
  · exact mixed_row_code082_index013
  · exact mixed_row_code082_index014
  · exact mixed_row_code082_index015
  · exact mixed_row_code082_index016
  · exact mixed_row_code082_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data
