/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/RowsPart11
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/RowsPart11.holo_row_code187_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes176Data.FactsPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code187_index000 :
    HoloNaturalRow directData (187 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 187 0 186 (sortPair 2 55) 1
  · change directData.holoMaps[187]!.pairNumbers[0]! = 186
    rw [holo_numbers_code187]
    decide
  · exact row_decode_of_list_query directData 186 (sortPair 2 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 55) 8 8 3 3 187
      masks002 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[187]!.signs[0]! = 1
    rw [holo_signs_code187]
    decide
  · exact Or.inl rfl

theorem holo_row_code187_index001 :
    HoloNaturalRow directData (187 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 187 1 1314 (sortPair 23 49) 1
  · change directData.holoMaps[187]!.pairNumbers[1]! = 1314
    rw [holo_numbers_code187]
    decide
  · exact row_decode_of_list_query directData 1314 (sortPair 23 49) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 23 49) 2 2 9 9 187
      masks023 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[187]!.signs[1]! = 1
    rw [holo_signs_code187]
    decide
  · exact Or.inl rfl

theorem holo_row_code187_index002 :
    HoloNaturalRow directData (187 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 187 2 1397 (sortPair 25 47) 1
  · change directData.holoMaps[187]!.pairNumbers[2]! = 1397
    rw [holo_numbers_code187]
    decide
  · exact row_decode_of_list_query directData 1397 (sortPair 25 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 25 47) 10 10 1 1 187
      masks025 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[187]!.signs[2]! = 1
    rw [holo_signs_code187]
    decide
  · exact Or.inl rfl

theorem holo_row_code187_index003 :
    HoloNaturalRow directData (187 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 187 3 1358 (sortPair 24 50) (-1)
  · change directData.holoMaps[187]!.pairNumbers[3]! = 1358
    rw [holo_numbers_code187]
    decide
  · exact row_decode_of_list_query directData 1358 (sortPair 24 50) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 24 50) 10 2 1 9 187
      masks024 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[187]!.signs[3]! = (-1)
    rw [holo_signs_code187]
    decide
  · exact Or.inr rfl

theorem holo_row_code187_index004 :
    HoloNaturalRow directData (187 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 187 4 1439 (sortPair 26 48) (-1)
  · change directData.holoMaps[187]!.pairNumbers[4]! = 1439
    rw [holo_numbers_code187]
    decide
  · exact row_decode_of_list_query directData 1439 (sortPair 26 48) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 26 48) 2 10 9 1 187
      masks026 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[187]!.signs[4]! = (-1)
    rw [holo_signs_code187]
    decide
  · exact Or.inr rfl

theorem holo_row_code187_index005 :
    HoloNaturalRow directData (187 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 187 5 1091 (sortPair 18 56) (-1)
  · change directData.holoMaps[187]!.pairNumbers[5]! = 1091
    rw [holo_numbers_code187]
    decide
  · exact row_decode_of_list_query directData 1091 (sortPair 18 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 18 56) 10 8 1 3 187
      masks018 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[187]!.signs[5]! = (-1)
    rw [holo_signs_code187]
    decide
  · exact Or.inr rfl

theorem holo_row_code187_index006 :
    HoloNaturalRow directData (187 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 187 6 1670 (sortPair 32 54) (-1)
  · change directData.holoMaps[187]!.pairNumbers[6]! = 1670
    rw [holo_numbers_code187]
    decide
  · exact row_decode_of_list_query directData 1670 (sortPair 32 54) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 32 54) 8 10 3 1 187
      masks032 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[187]!.signs[6]! = (-1)
    rw [holo_signs_code187]
    decide
  · exact Or.inr rfl

theorem holo_row_code187_index007 :
    HoloNaturalRow directData (187 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 187 7 1898 (sortPair 39 65) (-1)
  · change directData.holoMaps[187]!.pairNumbers[7]! = 1898
    rw [holo_numbers_code187]
    decide
  · exact row_decode_of_list_query directData 1898 (sortPair 39 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 39 65) 9 8 2 3 187
      masks039 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[187]!.signs[7]! = (-1)
    rw [holo_signs_code187]
    decide
  · exact Or.inr rfl

theorem holo_row_code187_index008 :
    HoloNaturalRow directData (187 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 187 8 2039 (sortPair 45 59) (-1)
  · change directData.holoMaps[187]!.pairNumbers[8]! = 2039
    rw [holo_numbers_code187]
    decide
  · exact row_decode_of_list_query directData 2039 (sortPair 45 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 45 59) 3 2 8 9 187
      masks045 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[187]!.signs[8]! = (-1)
    rw [holo_signs_code187]
    decide
  · exact Or.inr rfl

theorem holo_rows_code187 :
    ∀ i : Fin ((holoCoordinates directData).gram 187).dimension,
      HoloRowSound directData (187 : Fin 256) i := by
  apply holo_rows_of_natural directData 187 9 holo_dimension_code187
  intro j
  fin_cases j
  · exact holo_row_code187_index000
  · exact holo_row_code187_index001
  · exact holo_row_code187_index002
  · exact holo_row_code187_index003
  · exact holo_row_code187_index004
  · exact holo_row_code187_index005
  · exact holo_row_code187_index006
  · exact holo_row_code187_index007
  · exact holo_row_code187_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code187_index000 :
    MixedNaturalRow directData (187 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 187 0 189 (2,55) 1
  · change directData.mixedMaps[187]!.pairNumbers[0]! = 189
    rw [mixed_numbers_code187]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (2,55) 8 8 3 3 187
      masks002 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[187]!.signs[0]! = 1
    rw [mixed_signs_code187]
    decide
  · exact Or.inl rfl

theorem mixed_row_code187_index001 :
    MixedNaturalRow directData (187 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 187 1 1590 (23,49) 1
  · change directData.mixedMaps[187]!.pairNumbers[1]! = 1590
    rw [mixed_numbers_code187]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (23,49) 2 2 9 9 187
      masks023 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[187]!.signs[1]! = 1
    rw [mixed_signs_code187]
    decide
  · exact Or.inl rfl

theorem mixed_row_code187_index002 :
    MixedNaturalRow directData (187 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 187 2 1722 (25,47) 1
  · change directData.mixedMaps[187]!.pairNumbers[2]! = 1722
    rw [mixed_numbers_code187]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (25,47) 10 10 1 1 187
      masks025 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[187]!.signs[2]! = 1
    rw [mixed_signs_code187]
    decide
  · exact Or.inl rfl

theorem mixed_row_code187_index003 :
    MixedNaturalRow directData (187 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 187 3 1658 (24,50) (-1)
  · change directData.mixedMaps[187]!.pairNumbers[3]! = 1658
    rw [mixed_numbers_code187]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (24,50) 10 2 1 9 187
      masks024 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[187]!.signs[3]! = (-1)
    rw [mixed_signs_code187]
    decide
  · exact Or.inr rfl

theorem mixed_row_code187_index004 :
    MixedNaturalRow directData (187 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 187 4 1790 (26,48) (-1)
  · change directData.mixedMaps[187]!.pairNumbers[4]! = 1790
    rw [mixed_numbers_code187]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (26,48) 2 10 9 1 187
      masks026 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[187]!.signs[4]! = (-1)
    rw [mixed_signs_code187]
    decide
  · exact Or.inr rfl

theorem mixed_row_code187_index005 :
    MixedNaturalRow directData (187 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 187 5 1262 (18,56) (-1)
  · change directData.mixedMaps[187]!.pairNumbers[5]! = 1262
    rw [mixed_numbers_code187]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (18,56) 10 8 1 3 187
      masks018 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[187]!.signs[5]! = (-1)
    rw [mixed_signs_code187]
    decide
  · exact Or.inr rfl

theorem mixed_row_code187_index006 :
    MixedNaturalRow directData (187 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 187 6 2198 (32,54) (-1)
  · change directData.mixedMaps[187]!.pairNumbers[6]! = 2198
    rw [mixed_numbers_code187]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (32,54) 8 10 3 1 187
      masks032 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[187]!.signs[6]! = (-1)
    rw [mixed_signs_code187]
    decide
  · exact Or.inr rfl

theorem mixed_row_code187_index007 :
    MixedNaturalRow directData (187 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 187 7 3174 (47,25) 1
  · change directData.mixedMaps[187]!.pairNumbers[7]! = 3174
    rw [mixed_numbers_code187]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (47,25) 1 1 10 10 187
      masks047 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[187]!.signs[7]! = 1
    rw [mixed_signs_code187]
    decide
  · exact Or.inl rfl

theorem mixed_row_code187_index008 :
    MixedNaturalRow directData (187 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 187 8 3306 (49,23) 1
  · change directData.mixedMaps[187]!.pairNumbers[8]! = 3306
    rw [mixed_numbers_code187]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (49,23) 9 9 2 2 187
      masks049 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[187]!.signs[8]! = 1
    rw [mixed_signs_code187]
    decide
  · exact Or.inl rfl

theorem mixed_row_code187_index009 :
    MixedNaturalRow directData (187 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 187 9 3242 (48,26) (-1)
  · change directData.mixedMaps[187]!.pairNumbers[9]! = 3242
    rw [mixed_numbers_code187]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (48,26) 9 1 2 10 187
      masks048 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[187]!.signs[9]! = (-1)
    rw [mixed_signs_code187]
    decide
  · exact Or.inr rfl

theorem mixed_row_code187_index010 :
    MixedNaturalRow directData (187 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 187 10 3374 (50,24) (-1)
  · change directData.mixedMaps[187]!.pairNumbers[10]! = 3374
    rw [mixed_numbers_code187]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (50,24) 1 9 10 2 187
      masks050 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[187]!.signs[10]! = (-1)
    rw [mixed_signs_code187]
    decide
  · exact Or.inr rfl

theorem mixed_row_code187_index011 :
    MixedNaturalRow directData (187 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 187 11 3687 (55,2) 1
  · change directData.mixedMaps[187]!.pairNumbers[11]! = 3687
    rw [mixed_numbers_code187]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (55,2) 3 3 8 8 187
      masks055 masks002 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[187]!.signs[11]! = 1
    rw [mixed_signs_code187]
    decide
  · exact Or.inl rfl

theorem mixed_row_code187_index012 :
    MixedNaturalRow directData (187 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 187 12 3650 (54,32) (-1)
  · change directData.mixedMaps[187]!.pairNumbers[12]! = 3650
    rw [mixed_numbers_code187]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (54,32) 3 1 8 10 187
      masks054 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[187]!.signs[12]! = (-1)
    rw [mixed_signs_code187]
    decide
  · exact Or.inr rfl

theorem mixed_row_code187_index013 :
    MixedNaturalRow directData (187 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 187 13 3770 (56,18) (-1)
  · change directData.mixedMaps[187]!.pairNumbers[13]! = 3770
    rw [mixed_numbers_code187]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (56,18) 1 3 10 8 187
      masks056 masks018 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[187]!.signs[13]! = (-1)
    rw [mixed_signs_code187]
    decide
  · exact Or.inr rfl

theorem mixed_row_code187_index014 :
    MixedNaturalRow directData (187 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 187 14 2678 (39,65) (-1)
  · change directData.mixedMaps[187]!.pairNumbers[14]! = 2678
    rw [mixed_numbers_code187]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (39,65) 9 8 2 3 187
      masks039 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[187]!.signs[14]! = (-1)
    rw [mixed_signs_code187]
    decide
  · exact Or.inr rfl

theorem mixed_row_code187_index015 :
    MixedNaturalRow directData (187 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 187 15 3074 (45,59) (-1)
  · change directData.mixedMaps[187]!.pairNumbers[15]! = 3074
    rw [mixed_numbers_code187]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (45,59) 3 2 8 9 187
      masks045 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[187]!.signs[15]! = (-1)
    rw [mixed_signs_code187]
    decide
  · exact Or.inr rfl

theorem mixed_row_code187_index016 :
    MixedNaturalRow directData (187 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 187 16 3998 (59,45) (-1)
  · change directData.mixedMaps[187]!.pairNumbers[16]! = 3998
    rw [mixed_numbers_code187]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (59,45) 8 9 3 2 187
      masks059 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[187]!.signs[16]! = (-1)
    rw [mixed_signs_code187]
    decide
  · exact Or.inr rfl

theorem mixed_row_code187_index017 :
    MixedNaturalRow directData (187 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 187 17 4394 (65,39) (-1)
  · change directData.mixedMaps[187]!.pairNumbers[17]! = 4394
    rw [mixed_numbers_code187]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (65,39) 2 3 9 8 187
      masks065 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[187]!.signs[17]! = (-1)
    rw [mixed_signs_code187]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code187 :
    ∀ i : Fin ((mixedCoordinates directData).gram 187).dimension,
      MixedRowSound directData (187 : Fin 256) i := by
  apply mixed_rows_of_natural directData 187 18 mixed_dimension_code187
  intro j
  fin_cases j
  · exact mixed_row_code187_index000
  · exact mixed_row_code187_index001
  · exact mixed_row_code187_index002
  · exact mixed_row_code187_index003
  · exact mixed_row_code187_index004
  · exact mixed_row_code187_index005
  · exact mixed_row_code187_index006
  · exact mixed_row_code187_index007
  · exact mixed_row_code187_index008
  · exact mixed_row_code187_index009
  · exact mixed_row_code187_index010
  · exact mixed_row_code187_index011
  · exact mixed_row_code187_index012
  · exact mixed_row_code187_index013
  · exact mixed_row_code187_index014
  · exact mixed_row_code187_index015
  · exact mixed_row_code187_index016
  · exact mixed_row_code187_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data
