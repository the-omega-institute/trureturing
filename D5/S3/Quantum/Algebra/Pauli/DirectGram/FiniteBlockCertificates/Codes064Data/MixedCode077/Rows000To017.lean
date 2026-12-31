/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/MixedCode077/Rows000To017
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite mixed_rows_code077 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/MixedCode077/Rows000To017.mixed_rows_code077
   digest: Exact mixed_rows_code077 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes064Data.Code077Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code077_index000 :
    MixedNaturalRow directData (77 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 77 0 109 (1,42) 1
  · change directData.mixedMaps[77]!.pairNumbers[0]! = 109
    rw [mixed_numbers_code077]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (1,42) 8 0 5 4 77
      masks001 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[77]!.signs[0]! = 1
    rw [mixed_signs_code077]
    decide
  · exact Or.inl rfl

theorem mixed_row_code077_index001 :
    MixedNaturalRow directData (77 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 77 1 574 (8,38) 1
  · change directData.mixedMaps[77]!.pairNumbers[1]! = 574
    rw [mixed_numbers_code077]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (8,38) 4 4 9 0 77
      masks008 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[77]!.signs[1]! = 1
    rw [mixed_signs_code077]
    decide
  · exact Or.inl rfl

theorem mixed_row_code077_index002 :
    MixedNaturalRow directData (77 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 77 2 640 (9,37) 1
  · change directData.mixedMaps[77]!.pairNumbers[2]! = 640
    rw [mixed_numbers_code077]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (9,37) 12 4 1 0 77
      masks009 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[77]!.signs[2]! = 1
    rw [mixed_signs_code077]
    decide
  · exact Or.inl rfl

theorem mixed_row_code077_index003 :
    MixedNaturalRow directData (77 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 77 3 710 (10,40) 1
  · change directData.mixedMaps[77]!.pairNumbers[3]! = 710
    rw [mixed_numbers_code077]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (10,40) 12 12 1 8 77
      masks010 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[77]!.signs[3]! = 1
    rw [mixed_signs_code077]
    decide
  · exact Or.inl rfl

theorem mixed_row_code077_index004 :
    MixedNaturalRow directData (77 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 77 4 776 (11,39) 1
  · change directData.mixedMaps[77]!.pairNumbers[4]! = 776
    rw [mixed_numbers_code077]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (11,39) 4 12 9 8 77
      masks011 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[77]!.signs[4]! = 1
    rw [mixed_signs_code077]
    decide
  · exact Or.inl rfl

theorem mixed_row_code077_index005 :
    MixedNaturalRow directData (77 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 77 5 378 (5,43) (-1)
  · change directData.mixedMaps[77]!.pairNumbers[5]! = 378
    rw [mixed_numbers_code077]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (5,43) 12 0 1 4 77
      masks005 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[77]!.signs[5]! = (-1)
    rw [mixed_signs_code077]
    decide
  · exact Or.inr rfl

theorem mixed_row_code077_index006 :
    MixedNaturalRow directData (77 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 77 6 912 (13,41) (-1)
  · change directData.mixedMaps[77]!.pairNumbers[6]! = 912
    rw [mixed_numbers_code077]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (13,41) 8 4 5 0 77
      masks013 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[77]!.signs[6]! = (-1)
    rw [mixed_signs_code077]
    decide
  · exact Or.inr rfl

theorem mixed_row_code077_index007 :
    MixedNaturalRow directData (77 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 77 7 2488 (37,9) 1
  · change directData.mixedMaps[77]!.pairNumbers[7]! = 2488
    rw [mixed_numbers_code077]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (37,9) 1 0 12 4 77
      masks037 masks009 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[77]!.signs[7]! = 1
    rw [mixed_signs_code077]
    decide
  · exact Or.inl rfl

theorem mixed_row_code077_index008 :
    MixedNaturalRow directData (77 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 77 8 2554 (38,8) 1
  · change directData.mixedMaps[77]!.pairNumbers[8]! = 2554
    rw [mixed_numbers_code077]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (38,8) 9 0 4 4 77
      masks038 masks008 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[77]!.signs[8]! = 1
    rw [mixed_signs_code077]
    decide
  · exact Or.inl rfl

theorem mixed_row_code077_index009 :
    MixedNaturalRow directData (77 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 77 9 2624 (39,11) 1
  · change directData.mixedMaps[77]!.pairNumbers[9]! = 2624
    rw [mixed_numbers_code077]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (39,11) 9 8 4 12 77
      masks039 masks011 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[77]!.signs[9]! = 1
    rw [mixed_signs_code077]
    decide
  · exact Or.inl rfl

theorem mixed_row_code077_index010 :
    MixedNaturalRow directData (77 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 77 10 2690 (40,10) 1
  · change directData.mixedMaps[77]!.pairNumbers[10]! = 2690
    rw [mixed_numbers_code077]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (40,10) 1 8 12 12 77
      masks040 masks010 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[77]!.signs[10]! = 1
    rw [mixed_signs_code077]
    decide
  · exact Or.inl rfl

theorem mixed_row_code077_index011 :
    MixedNaturalRow directData (77 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 77 11 2815 (42,1) 1
  · change directData.mixedMaps[77]!.pairNumbers[11]! = 2815
    rw [mixed_numbers_code077]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (42,1) 5 4 8 0 77
      masks042 masks001 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[77]!.signs[11]! = 1
    rw [mixed_signs_code077]
    decide
  · exact Or.inl rfl

theorem mixed_row_code077_index012 :
    MixedNaturalRow directData (77 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 77 12 2760 (41,13) (-1)
  · change directData.mixedMaps[77]!.pairNumbers[12]! = 2760
    rw [mixed_numbers_code077]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (41,13) 5 0 8 4 77
      masks041 masks013 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[77]!.signs[12]! = (-1)
    rw [mixed_signs_code077]
    decide
  · exact Or.inr rfl

theorem mixed_row_code077_index013 :
    MixedNaturalRow directData (77 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 77 13 2886 (43,5) (-1)
  · change directData.mixedMaps[77]!.pairNumbers[13]! = 2886
    rw [mixed_numbers_code077]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (43,5) 1 4 12 0 77
      masks043 masks005 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[77]!.signs[13]! = (-1)
    rw [mixed_signs_code077]
    decide
  · exact Or.inr rfl

theorem mixed_row_code077_index014 :
    MixedNaturalRow directData (77 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 77 14 3278 (48,62) 1
  · change directData.mixedMaps[77]!.pairNumbers[14]! = 3278
    rw [mixed_numbers_code077]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (48,62) 9 1 4 5 77
      masks048 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[77]!.signs[14]! = 1
    rw [mixed_signs_code077]
    decide
  · exact Or.inl rfl

theorem mixed_row_code077_index015 :
    MixedNaturalRow directData (77 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 77 15 3542 (52,58) 1
  · change directData.mixedMaps[77]!.pairNumbers[15]! = 3542
    rw [mixed_numbers_code077]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (52,58) 5 5 8 1 77
      masks052 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[77]!.signs[15]! = 1
    rw [mixed_signs_code077]
    decide
  · exact Or.inl rfl

theorem mixed_row_code077_index016 :
    MixedNaturalRow directData (77 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 77 16 3938 (58,52) 1
  · change directData.mixedMaps[77]!.pairNumbers[16]! = 3938
    rw [mixed_numbers_code077]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (58,52) 8 1 5 5 77
      masks058 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[77]!.signs[16]! = 1
    rw [mixed_signs_code077]
    decide
  · exact Or.inl rfl

theorem mixed_row_code077_index017 :
    MixedNaturalRow directData (77 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 77 17 4202 (62,48) 1
  · change directData.mixedMaps[77]!.pairNumbers[17]! = 4202
    rw [mixed_numbers_code077]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (62,48) 4 5 9 1 77
      masks062 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[77]!.signs[17]! = 1
    rw [mixed_signs_code077]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code077 :
    ∀ i : Fin ((mixedCoordinates directData).gram 77).dimension,
      MixedRowSound directData (77 : Fin 256) i := by
  apply mixed_rows_of_natural directData 77 18 mixed_dimension_code077
  intro j
  fin_cases j
  · exact mixed_row_code077_index000
  · exact mixed_row_code077_index001
  · exact mixed_row_code077_index002
  · exact mixed_row_code077_index003
  · exact mixed_row_code077_index004
  · exact mixed_row_code077_index005
  · exact mixed_row_code077_index006
  · exact mixed_row_code077_index007
  · exact mixed_row_code077_index008
  · exact mixed_row_code077_index009
  · exact mixed_row_code077_index010
  · exact mixed_row_code077_index011
  · exact mixed_row_code077_index012
  · exact mixed_row_code077_index013
  · exact mixed_row_code077_index014
  · exact mixed_row_code077_index015
  · exact mixed_row_code077_index016
  · exact mixed_row_code077_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data
