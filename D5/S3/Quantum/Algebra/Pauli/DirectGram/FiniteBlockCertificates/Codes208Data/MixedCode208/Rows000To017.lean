/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/MixedCode208/Rows000To017
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite mixed_rows_code208 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/MixedCode208/Rows000To017.mixed_rows_code208
   digest: Exact mixed_rows_code208 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes208Data.Code208Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code208_index000 :
    MixedNaturalRow directData (208 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 208 0 264 (3,63) 1
  · change directData.mixedMaps[208]!.pairNumbers[0]! = 264
    rw [mixed_numbers_code208]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (3,63) 0 8 0 5 208
      masks003 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[208]!.signs[0]! = 1
    rw [mixed_signs_code208]
    decide
  · exact Or.inl rfl

theorem mixed_row_code208_index001 :
    MixedNaturalRow directData (208 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 208 1 864 (12,60) 1
  · change directData.mixedMaps[208]!.pairNumbers[1]! = 864
    rw [mixed_numbers_code208]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (12,60) 0 4 0 9 208
      masks012 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[208]!.signs[1]! = 1
    rw [mixed_signs_code208]
    decide
  · exact Or.inl rfl

theorem mixed_row_code208_index002 :
    MixedNaturalRow directData (208 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 208 2 1062 (15,57) 1
  · change directData.mixedMaps[208]!.pairNumbers[2]! = 1062
    rw [mixed_numbers_code208]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (15,57) 0 12 0 1 208
      masks015 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[208]!.signs[2]! = 1
    rw [mixed_signs_code208]
    decide
  · exact Or.inl rfl

theorem mixed_row_code208_index003 :
    MixedNaturalRow directData (208 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 208 3 996 (14,58) (-1)
  · change directData.mixedMaps[208]!.pairNumbers[3]! = 996
    rw [mixed_numbers_code208]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (14,58) 8 12 8 1 208
      masks014 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[208]!.signs[3]! = (-1)
    rw [mixed_signs_code208]
    decide
  · exact Or.inr rfl

theorem mixed_row_code208_index004 :
    MixedNaturalRow directData (208 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 208 4 930 (13,59) (-1)
  · change directData.mixedMaps[208]!.pairNumbers[4]! = 930
    rw [mixed_numbers_code208]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (13,59) 8 4 8 9 208
      masks013 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[208]!.signs[4]! = (-1)
    rw [mixed_signs_code208]
    decide
  · exact Or.inr rfl

theorem mixed_row_code208_index005 :
    MixedNaturalRow directData (208 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 208 5 798 (11,61) (-1)
  · change directData.mixedMaps[208]!.pairNumbers[5]! = 798
    rw [mixed_numbers_code208]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (11,61) 4 12 4 1 208
      masks011 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[208]!.signs[5]! = (-1)
    rw [mixed_signs_code208]
    decide
  · exact Or.inr rfl

theorem mixed_row_code208_index006 :
    MixedNaturalRow directData (208 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 208 6 531 (7,62) (-1)
  · change directData.mixedMaps[208]!.pairNumbers[6]! = 531
    rw [mixed_numbers_code208]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (7,62) 4 8 4 5 208
      masks007 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[208]!.signs[6]! = (-1)
    rw [mixed_signs_code208]
    decide
  · exact Or.inr rfl

theorem mixed_row_code208_index007 :
    MixedNaturalRow directData (208 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 208 7 3834 (57,15) 1
  · change directData.mixedMaps[208]!.pairNumbers[7]! = 3834
    rw [mixed_numbers_code208]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (57,15) 0 1 0 12 208
      masks057 masks015 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[208]!.signs[7]! = 1
    rw [mixed_signs_code208]
    decide
  · exact Or.inl rfl

theorem mixed_row_code208_index008 :
    MixedNaturalRow directData (208 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 208 8 4032 (60,12) 1
  · change directData.mixedMaps[208]!.pairNumbers[8]! = 4032
    rw [mixed_numbers_code208]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (60,12) 0 9 0 4 208
      masks060 masks012 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[208]!.signs[8]! = 1
    rw [mixed_signs_code208]
    decide
  · exact Or.inl rfl

theorem mixed_row_code208_index009 :
    MixedNaturalRow directData (208 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 208 9 3966 (59,13) (-1)
  · change directData.mixedMaps[208]!.pairNumbers[9]! = 3966
    rw [mixed_numbers_code208]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (59,13) 8 9 8 4 208
      masks059 masks013 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[208]!.signs[9]! = (-1)
    rw [mixed_signs_code208]
    decide
  · exact Or.inr rfl

theorem mixed_row_code208_index010 :
    MixedNaturalRow directData (208 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 208 10 3900 (58,14) (-1)
  · change directData.mixedMaps[208]!.pairNumbers[10]! = 3900
    rw [mixed_numbers_code208]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (58,14) 8 1 8 12 208
      masks058 masks014 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[208]!.signs[10]! = (-1)
    rw [mixed_signs_code208]
    decide
  · exact Or.inr rfl

theorem mixed_row_code208_index011 :
    MixedNaturalRow directData (208 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 208 11 4224 (63,3) 1
  · change directData.mixedMaps[208]!.pairNumbers[11]! = 4224
    rw [mixed_numbers_code208]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (63,3) 0 5 0 8 208
      masks063 masks003 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[208]!.signs[11]! = 1
    rw [mixed_signs_code208]
    decide
  · exact Or.inl rfl

theorem mixed_row_code208_index012 :
    MixedNaturalRow directData (208 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 208 12 4161 (62,7) (-1)
  · change directData.mixedMaps[208]!.pairNumbers[12]! = 4161
    rw [mixed_numbers_code208]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (62,7) 4 5 4 8 208
      masks062 masks007 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[208]!.signs[12]! = (-1)
    rw [mixed_signs_code208]
    decide
  · exact Or.inr rfl

theorem mixed_row_code208_index013 :
    MixedNaturalRow directData (208 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 208 13 4098 (61,11) (-1)
  · change directData.mixedMaps[208]!.pairNumbers[13]! = 4098
    rw [mixed_numbers_code208]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (61,11) 4 1 4 12 208
      masks061 masks011 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[208]!.signs[13]! = (-1)
    rw [mixed_signs_code208]
    decide
  · exact Or.inr rfl

theorem mixed_row_code208_index014 :
    MixedNaturalRow directData (208 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 208 14 3393 (50,43) (-1)
  · change directData.mixedMaps[208]!.pairNumbers[14]! = 3393
    rw [mixed_numbers_code208]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (50,43) 1 9 1 4 208
      masks050 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[208]!.signs[14]! = (-1)
    rw [mixed_signs_code208]
    decide
  · exact Or.inr rfl

theorem mixed_row_code208_index015 :
    MixedNaturalRow directData (208 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 208 15 3591 (53,40) (-1)
  · change directData.mixedMaps[208]!.pairNumbers[15]! = 3591
    rw [mixed_numbers_code208]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (53,40) 1 5 1 8 208
      masks053 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[208]!.signs[15]! = (-1)
    rw [mixed_signs_code208]
    decide
  · exact Or.inr rfl

theorem mixed_row_code208_index016 :
    MixedNaturalRow directData (208 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 208 16 2733 (40,53) (-1)
  · change directData.mixedMaps[208]!.pairNumbers[16]! = 2733
    rw [mixed_numbers_code208]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (40,53) 1 8 1 5 208
      masks040 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[208]!.signs[16]! = (-1)
    rw [mixed_signs_code208]
    decide
  · exact Or.inr rfl

theorem mixed_row_code208_index017 :
    MixedNaturalRow directData (208 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 208 17 2931 (43,50) (-1)
  · change directData.mixedMaps[208]!.pairNumbers[17]! = 2931
    rw [mixed_numbers_code208]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (43,50) 1 4 1 9 208
      masks043 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[208]!.signs[17]! = (-1)
    rw [mixed_signs_code208]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code208 :
    ∀ i : Fin ((mixedCoordinates directData).gram 208).dimension,
      MixedRowSound directData (208 : Fin 256) i := by
  apply mixed_rows_of_natural directData 208 18 mixed_dimension_code208
  intro j
  fin_cases j
  · exact mixed_row_code208_index000
  · exact mixed_row_code208_index001
  · exact mixed_row_code208_index002
  · exact mixed_row_code208_index003
  · exact mixed_row_code208_index004
  · exact mixed_row_code208_index005
  · exact mixed_row_code208_index006
  · exact mixed_row_code208_index007
  · exact mixed_row_code208_index008
  · exact mixed_row_code208_index009
  · exact mixed_row_code208_index010
  · exact mixed_row_code208_index011
  · exact mixed_row_code208_index012
  · exact mixed_row_code208_index013
  · exact mixed_row_code208_index014
  · exact mixed_row_code208_index015
  · exact mixed_row_code208_index016
  · exact mixed_row_code208_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data
