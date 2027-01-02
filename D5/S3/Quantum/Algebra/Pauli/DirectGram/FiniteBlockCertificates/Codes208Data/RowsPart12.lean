/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/RowsPart12
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/RowsPart12.holo_row_code220_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes208Data.FactsPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code220_index000 :
    HoloNaturalRow directData (220 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 220 0 193 (sortPair 2 62) 1
  · change directData.holoMaps[220]!.pairNumbers[0]! = 193
    rw [holo_numbers_code220]
    decide
  · exact row_decode_of_list_query directData 193 (sortPair 2 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 62) 8 8 4 5 220
      masks002 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[220]!.signs[0]! = 1
    rw [holo_signs_code220]
    decide
  · exact Or.inl rfl

theorem holo_row_code220_index001 :
    HoloNaturalRow directData (220 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 220 1 559 (sortPair 8 59) 1
  · change directData.holoMaps[220]!.pairNumbers[1]! = 559
    rw [holo_numbers_code220]
    decide
  · exact row_decode_of_list_query directData 559 (sortPair 8 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 8 59) 4 4 8 9 220
      masks008 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[220]!.signs[1]! = 1
    rw [holo_signs_code220]
    decide
  · exact Or.inl rfl

theorem holo_row_code220_index002 :
    HoloNaturalRow directData (220 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 220 2 672 (sortPair 10 57) 1
  · change directData.holoMaps[220]!.pairNumbers[2]! = 672
    rw [holo_numbers_code220]
    decide
  · exact row_decode_of_list_query directData 672 (sortPair 10 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 57) 12 12 0 1 220
      masks010 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[220]!.signs[2]! = 1
    rw [holo_signs_code220]
    decide
  · exact Or.inl rfl

theorem holo_row_code220_index003 :
    HoloNaturalRow directData (220 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 220 3 618 (sortPair 9 60) (-1)
  · change directData.holoMaps[220]!.pairNumbers[3]! = 618
    rw [holo_numbers_code220]
    decide
  · exact row_decode_of_list_query directData 618 (sortPair 9 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 9 60) 12 4 0 9 220
      masks009 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[220]!.signs[3]! = (-1)
    rw [holo_signs_code220]
    decide
  · exact Or.inr rfl

theorem holo_row_code220_index004 :
    HoloNaturalRow directData (220 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 220 4 729 (sortPair 11 58) (-1)
  · change directData.holoMaps[220]!.pairNumbers[4]! = 729
    rw [holo_numbers_code220]
    decide
  · exact row_decode_of_list_query directData 729 (sortPair 11 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 58) 4 12 8 1 220
      masks011 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[220]!.signs[4]! = (-1)
    rw [holo_signs_code220]
    decide
  · exact Or.inr rfl

theorem holo_row_code220_index005 :
    HoloNaturalRow directData (220 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 220 5 444 (sortPair 6 63) (-1)
  · change directData.holoMaps[220]!.pairNumbers[5]! = 444
    rw [holo_numbers_code220]
    decide
  · exact row_decode_of_list_query directData 444 (sortPair 6 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 63) 12 8 0 5 220
      masks006 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[220]!.signs[5]! = (-1)
    rw [holo_signs_code220]
    decide
  · exact Or.inr rfl

theorem holo_row_code220_index006 :
    HoloNaturalRow directData (220 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 220 6 894 (sortPair 14 61) (-1)
  · change directData.holoMaps[220]!.pairNumbers[6]! = 894
    rw [holo_numbers_code220]
    decide
  · exact row_decode_of_list_query directData 894 (sortPair 14 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 61) 8 12 4 1 220
      masks014 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[220]!.signs[6]! = (-1)
    rw [holo_signs_code220]
    decide
  · exact Or.inr rfl

theorem holo_row_code220_index007 :
    HoloNaturalRow directData (220 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 220 7 1960 (sortPair 42 49) (-1)
  · change directData.holoMaps[220]!.pairNumbers[7]! = 1960
    rw [holo_numbers_code220]
    decide
  · exact row_decode_of_list_query directData 1960 (sortPair 42 49) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 42 49) 5 4 9 9 220
      masks042 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[220]!.signs[7]! = (-1)
    rw [holo_signs_code220]
    decide
  · exact Or.inr rfl

theorem holo_row_code220_index008 :
    HoloNaturalRow directData (220 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 220 8 1885 (sortPair 39 52) (-1)
  · change directData.holoMaps[220]!.pairNumbers[8]! = 1885
    rw [holo_numbers_code220]
    decide
  · exact row_decode_of_list_query directData 1885 (sortPair 39 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 39 52) 9 8 5 5 220
      masks039 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[220]!.signs[8]! = (-1)
    rw [holo_signs_code220]
    decide
  · exact Or.inr rfl

theorem holo_rows_code220 :
    ∀ i : Fin ((holoCoordinates directData).gram 220).dimension,
      HoloRowSound directData (220 : Fin 256) i := by
  apply holo_rows_of_natural directData 220 9 holo_dimension_code220
  intro j
  fin_cases j
  · exact holo_row_code220_index000
  · exact holo_row_code220_index001
  · exact holo_row_code220_index002
  · exact holo_row_code220_index003
  · exact holo_row_code220_index004
  · exact holo_row_code220_index005
  · exact holo_row_code220_index006
  · exact holo_row_code220_index007
  · exact holo_row_code220_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code220_index000 :
    MixedNaturalRow directData (220 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 220 0 196 (2,62) 1
  · change directData.mixedMaps[220]!.pairNumbers[0]! = 196
    rw [mixed_numbers_code220]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (2,62) 8 8 4 5 220
      masks002 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[220]!.signs[0]! = 1
    rw [mixed_signs_code220]
    decide
  · exact Or.inl rfl

theorem mixed_row_code220_index001 :
    MixedNaturalRow directData (220 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 220 1 595 (8,59) 1
  · change directData.mixedMaps[220]!.pairNumbers[1]! = 595
    rw [mixed_numbers_code220]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (8,59) 4 4 8 9 220
      masks008 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[220]!.signs[1]! = 1
    rw [mixed_signs_code220]
    decide
  · exact Or.inl rfl

theorem mixed_row_code220_index002 :
    MixedNaturalRow directData (220 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 220 2 727 (10,57) 1
  · change directData.mixedMaps[220]!.pairNumbers[2]! = 727
    rw [mixed_numbers_code220]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (10,57) 12 12 0 1 220
      masks010 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[220]!.signs[2]! = 1
    rw [mixed_signs_code220]
    decide
  · exact Or.inl rfl

theorem mixed_row_code220_index003 :
    MixedNaturalRow directData (220 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 220 3 663 (9,60) (-1)
  · change directData.mixedMaps[220]!.pairNumbers[3]! = 663
    rw [mixed_numbers_code220]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (9,60) 12 4 0 9 220
      masks009 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[220]!.signs[3]! = (-1)
    rw [mixed_signs_code220]
    decide
  · exact Or.inr rfl

theorem mixed_row_code220_index004 :
    MixedNaturalRow directData (220 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 220 4 795 (11,58) (-1)
  · change directData.mixedMaps[220]!.pairNumbers[4]! = 795
    rw [mixed_numbers_code220]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (11,58) 4 12 8 1 220
      masks011 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[220]!.signs[4]! = (-1)
    rw [mixed_signs_code220]
    decide
  · exact Or.inr rfl

theorem mixed_row_code220_index005 :
    MixedNaturalRow directData (220 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 220 5 465 (6,63) (-1)
  · change directData.mixedMaps[220]!.pairNumbers[5]! = 465
    rw [mixed_numbers_code220]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (6,63) 12 8 0 5 220
      masks006 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[220]!.signs[5]! = (-1)
    rw [mixed_signs_code220]
    decide
  · exact Or.inr rfl

theorem mixed_row_code220_index006 :
    MixedNaturalRow directData (220 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 220 6 999 (14,61) (-1)
  · change directData.mixedMaps[220]!.pairNumbers[6]! = 999
    rw [mixed_numbers_code220]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (14,61) 8 12 4 1 220
      masks014 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[220]!.signs[6]! = (-1)
    rw [mixed_signs_code220]
    decide
  · exact Or.inr rfl

theorem mixed_row_code220_index007 :
    MixedNaturalRow directData (220 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 220 7 3829 (57,10) 1
  · change directData.mixedMaps[220]!.pairNumbers[7]! = 3829
    rw [mixed_numbers_code220]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (57,10) 0 1 12 12 220
      masks057 masks010 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[220]!.signs[7]! = 1
    rw [mixed_signs_code220]
    decide
  · exact Or.inl rfl

theorem mixed_row_code220_index008 :
    MixedNaturalRow directData (220 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 220 8 3961 (59,8) 1
  · change directData.mixedMaps[220]!.pairNumbers[8]! = 3961
    rw [mixed_numbers_code220]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (59,8) 8 9 4 4 220
      masks059 masks008 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[220]!.signs[8]! = 1
    rw [mixed_signs_code220]
    decide
  · exact Or.inl rfl

theorem mixed_row_code220_index009 :
    MixedNaturalRow directData (220 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 220 9 3897 (58,11) (-1)
  · change directData.mixedMaps[220]!.pairNumbers[9]! = 3897
    rw [mixed_numbers_code220]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (58,11) 8 1 4 12 220
      masks058 masks011 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[220]!.signs[9]! = (-1)
    rw [mixed_signs_code220]
    decide
  · exact Or.inr rfl

theorem mixed_row_code220_index010 :
    MixedNaturalRow directData (220 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 220 10 4029 (60,9) (-1)
  · change directData.mixedMaps[220]!.pairNumbers[10]! = 4029
    rw [mixed_numbers_code220]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (60,9) 0 9 12 4 220
      masks060 masks009 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[220]!.signs[10]! = (-1)
    rw [mixed_signs_code220]
    decide
  · exact Or.inr rfl

theorem mixed_row_code220_index011 :
    MixedNaturalRow directData (220 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 220 11 4156 (62,2) 1
  · change directData.mixedMaps[220]!.pairNumbers[11]! = 4156
    rw [mixed_numbers_code220]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (62,2) 4 5 8 8 220
      masks062 masks002 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[220]!.signs[11]! = 1
    rw [mixed_signs_code220]
    decide
  · exact Or.inl rfl

theorem mixed_row_code220_index012 :
    MixedNaturalRow directData (220 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 220 12 4101 (61,14) (-1)
  · change directData.mixedMaps[220]!.pairNumbers[12]! = 4101
    rw [mixed_numbers_code220]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (61,14) 4 1 8 12 220
      masks061 masks014 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[220]!.signs[12]! = (-1)
    rw [mixed_signs_code220]
    decide
  · exact Or.inr rfl

theorem mixed_row_code220_index013 :
    MixedNaturalRow directData (220 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 220 13 4227 (63,6) (-1)
  · change directData.mixedMaps[220]!.pairNumbers[13]! = 4227
    rw [mixed_numbers_code220]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (63,6) 0 5 12 8 220
      masks063 masks006 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[220]!.signs[13]! = (-1)
    rw [mixed_signs_code220]
    decide
  · exact Or.inr rfl

theorem mixed_row_code220_index014 :
    MixedNaturalRow directData (220 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 220 14 3325 (49,42) (-1)
  · change directData.mixedMaps[220]!.pairNumbers[14]! = 3325
    rw [mixed_numbers_code220]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (49,42) 9 9 5 4 220
      masks049 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[220]!.signs[14]! = (-1)
    rw [mixed_signs_code220]
    decide
  · exact Or.inr rfl

theorem mixed_row_code220_index015 :
    MixedNaturalRow directData (220 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 220 15 3523 (52,39) (-1)
  · change directData.mixedMaps[220]!.pairNumbers[15]! = 3523
    rw [mixed_numbers_code220]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (52,39) 5 5 9 8 220
      masks052 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[220]!.signs[15]! = (-1)
    rw [mixed_signs_code220]
    decide
  · exact Or.inr rfl

theorem mixed_row_code220_index016 :
    MixedNaturalRow directData (220 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 220 16 2665 (39,52) (-1)
  · change directData.mixedMaps[220]!.pairNumbers[16]! = 2665
    rw [mixed_numbers_code220]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (39,52) 9 8 5 5 220
      masks039 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[220]!.signs[16]! = (-1)
    rw [mixed_signs_code220]
    decide
  · exact Or.inr rfl

theorem mixed_row_code220_index017 :
    MixedNaturalRow directData (220 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 220 17 2863 (42,49) (-1)
  · change directData.mixedMaps[220]!.pairNumbers[17]! = 2863
    rw [mixed_numbers_code220]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (42,49) 5 4 9 9 220
      masks042 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[220]!.signs[17]! = (-1)
    rw [mixed_signs_code220]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code220 :
    ∀ i : Fin ((mixedCoordinates directData).gram 220).dimension,
      MixedRowSound directData (220 : Fin 256) i := by
  apply mixed_rows_of_natural directData 220 18 mixed_dimension_code220
  intro j
  fin_cases j
  · exact mixed_row_code220_index000
  · exact mixed_row_code220_index001
  · exact mixed_row_code220_index002
  · exact mixed_row_code220_index003
  · exact mixed_row_code220_index004
  · exact mixed_row_code220_index005
  · exact mixed_row_code220_index006
  · exact mixed_row_code220_index007
  · exact mixed_row_code220_index008
  · exact mixed_row_code220_index009
  · exact mixed_row_code220_index010
  · exact mixed_row_code220_index011
  · exact mixed_row_code220_index012
  · exact mixed_row_code220_index013
  · exact mixed_row_code220_index014
  · exact mixed_row_code220_index015
  · exact mixed_row_code220_index016
  · exact mixed_row_code220_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data
