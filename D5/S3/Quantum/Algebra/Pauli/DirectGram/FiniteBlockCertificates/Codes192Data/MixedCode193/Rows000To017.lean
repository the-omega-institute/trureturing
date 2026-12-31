/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/MixedCode193/Rows000To017
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite mixed_rows_code193 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/MixedCode193/Rows000To017.mixed_rows_code193
   digest: Exact mixed_rows_code193 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes192Data.Code193Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code193_index000 :
    MixedNaturalRow directData (193 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 193 0 244 (3,43) 1
  · change directData.mixedMaps[193]!.pairNumbers[0]! = 244
    rw [mixed_numbers_code193]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (3,43) 0 8 1 4 193
      masks003 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[193]!.signs[0]! = 1
    rw [mixed_signs_code193]
    decide
  · exact Or.inl rfl

theorem mixed_row_code193_index001 :
    MixedNaturalRow directData (193 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 193 1 844 (12,40) 1
  · change directData.mixedMaps[193]!.pairNumbers[1]! = 844
    rw [mixed_numbers_code193]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (12,40) 0 4 1 8 193
      masks012 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[193]!.signs[1]! = 1
    rw [mixed_signs_code193]
    decide
  · exact Or.inl rfl

theorem mixed_row_code193_index002 :
    MixedNaturalRow directData (193 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 193 2 1042 (15,37) 1
  · change directData.mixedMaps[193]!.pairNumbers[2]! = 1042
    rw [mixed_numbers_code193]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (15,37) 0 12 1 0 193
      masks015 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[193]!.signs[2]! = 1
    rw [mixed_signs_code193]
    decide
  · exact Or.inl rfl

theorem mixed_row_code193_index003 :
    MixedNaturalRow directData (193 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 193 3 976 (14,38) (-1)
  · change directData.mixedMaps[193]!.pairNumbers[3]! = 976
    rw [mixed_numbers_code193]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (14,38) 8 12 9 0 193
      masks014 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[193]!.signs[3]! = (-1)
    rw [mixed_signs_code193]
    decide
  · exact Or.inr rfl

theorem mixed_row_code193_index004 :
    MixedNaturalRow directData (193 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 193 4 910 (13,39) (-1)
  · change directData.mixedMaps[193]!.pairNumbers[4]! = 910
    rw [mixed_numbers_code193]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (13,39) 8 4 9 8 193
      masks013 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[193]!.signs[4]! = (-1)
    rw [mixed_signs_code193]
    decide
  · exact Or.inr rfl

theorem mixed_row_code193_index005 :
    MixedNaturalRow directData (193 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 193 5 778 (11,41) (-1)
  · change directData.mixedMaps[193]!.pairNumbers[5]! = 778
    rw [mixed_numbers_code193]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (11,41) 4 12 5 0 193
      masks011 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[193]!.signs[5]! = (-1)
    rw [mixed_signs_code193]
    decide
  · exact Or.inr rfl

theorem mixed_row_code193_index006 :
    MixedNaturalRow directData (193 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 193 6 511 (7,42) (-1)
  · change directData.mixedMaps[193]!.pairNumbers[6]! = 511
    rw [mixed_numbers_code193]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (7,42) 4 8 5 4 193
      masks007 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[193]!.signs[6]! = (-1)
    rw [mixed_signs_code193]
    decide
  · exact Or.inr rfl

theorem mixed_row_code193_index007 :
    MixedNaturalRow directData (193 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 193 7 2494 (37,15) 1
  · change directData.mixedMaps[193]!.pairNumbers[7]! = 2494
    rw [mixed_numbers_code193]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (37,15) 1 0 0 12 193
      masks037 masks015 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[193]!.signs[7]! = 1
    rw [mixed_signs_code193]
    decide
  · exact Or.inl rfl

theorem mixed_row_code193_index008 :
    MixedNaturalRow directData (193 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 193 8 2692 (40,12) 1
  · change directData.mixedMaps[193]!.pairNumbers[8]! = 2692
    rw [mixed_numbers_code193]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (40,12) 1 8 0 4 193
      masks040 masks012 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[193]!.signs[8]! = 1
    rw [mixed_signs_code193]
    decide
  · exact Or.inl rfl

theorem mixed_row_code193_index009 :
    MixedNaturalRow directData (193 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 193 9 2626 (39,13) (-1)
  · change directData.mixedMaps[193]!.pairNumbers[9]! = 2626
    rw [mixed_numbers_code193]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (39,13) 9 8 8 4 193
      masks039 masks013 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[193]!.signs[9]! = (-1)
    rw [mixed_signs_code193]
    decide
  · exact Or.inr rfl

theorem mixed_row_code193_index010 :
    MixedNaturalRow directData (193 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 193 10 2560 (38,14) (-1)
  · change directData.mixedMaps[193]!.pairNumbers[10]! = 2560
    rw [mixed_numbers_code193]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (38,14) 9 0 8 12 193
      masks038 masks014 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[193]!.signs[10]! = (-1)
    rw [mixed_signs_code193]
    decide
  · exact Or.inr rfl

theorem mixed_row_code193_index011 :
    MixedNaturalRow directData (193 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 193 11 2884 (43,3) 1
  · change directData.mixedMaps[193]!.pairNumbers[11]! = 2884
    rw [mixed_numbers_code193]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (43,3) 1 4 0 8 193
      masks043 masks003 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[193]!.signs[11]! = 1
    rw [mixed_signs_code193]
    decide
  · exact Or.inl rfl

theorem mixed_row_code193_index012 :
    MixedNaturalRow directData (193 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 193 12 2821 (42,7) (-1)
  · change directData.mixedMaps[193]!.pairNumbers[12]! = 2821
    rw [mixed_numbers_code193]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (42,7) 5 4 4 8 193
      masks042 masks007 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[193]!.signs[12]! = (-1)
    rw [mixed_signs_code193]
    decide
  · exact Or.inr rfl

theorem mixed_row_code193_index013 :
    MixedNaturalRow directData (193 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 193 13 2758 (41,11) (-1)
  · change directData.mixedMaps[193]!.pairNumbers[13]! = 2758
    rw [mixed_numbers_code193]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (41,11) 5 0 4 12 193
      masks041 masks011 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[193]!.signs[13]! = (-1)
    rw [mixed_signs_code193]
    decide
  · exact Or.inr rfl

theorem mixed_row_code193_index014 :
    MixedNaturalRow directData (193 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 193 14 3413 (50,63) 1
  · change directData.mixedMaps[193]!.pairNumbers[14]! = 3413
    rw [mixed_numbers_code193]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (50,63) 1 9 0 5 193
      masks050 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[193]!.signs[14]! = 1
    rw [mixed_signs_code193]
    decide
  · exact Or.inl rfl

theorem mixed_row_code193_index015 :
    MixedNaturalRow directData (193 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 193 15 3611 (53,60) 1
  · change directData.mixedMaps[193]!.pairNumbers[15]! = 3611
    rw [mixed_numbers_code193]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (53,60) 1 5 0 9 193
      masks053 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[193]!.signs[15]! = 1
    rw [mixed_signs_code193]
    decide
  · exact Or.inl rfl

theorem mixed_row_code193_index016 :
    MixedNaturalRow directData (193 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 193 16 4073 (60,53) 1
  · change directData.mixedMaps[193]!.pairNumbers[16]! = 4073
    rw [mixed_numbers_code193]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (60,53) 0 9 1 5 193
      masks060 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[193]!.signs[16]! = 1
    rw [mixed_signs_code193]
    decide
  · exact Or.inl rfl

theorem mixed_row_code193_index017 :
    MixedNaturalRow directData (193 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 193 17 4271 (63,50) 1
  · change directData.mixedMaps[193]!.pairNumbers[17]! = 4271
    rw [mixed_numbers_code193]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (63,50) 0 5 1 9 193
      masks063 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[193]!.signs[17]! = 1
    rw [mixed_signs_code193]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code193 :
    ∀ i : Fin ((mixedCoordinates directData).gram 193).dimension,
      MixedRowSound directData (193 : Fin 256) i := by
  apply mixed_rows_of_natural directData 193 18 mixed_dimension_code193
  intro j
  fin_cases j
  · exact mixed_row_code193_index000
  · exact mixed_row_code193_index001
  · exact mixed_row_code193_index002
  · exact mixed_row_code193_index003
  · exact mixed_row_code193_index004
  · exact mixed_row_code193_index005
  · exact mixed_row_code193_index006
  · exact mixed_row_code193_index007
  · exact mixed_row_code193_index008
  · exact mixed_row_code193_index009
  · exact mixed_row_code193_index010
  · exact mixed_row_code193_index011
  · exact mixed_row_code193_index012
  · exact mixed_row_code193_index013
  · exact mixed_row_code193_index014
  · exact mixed_row_code193_index015
  · exact mixed_row_code193_index016
  · exact mixed_row_code193_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data
