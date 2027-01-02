/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/RowsPart03
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/RowsPart03.holo_row_code179_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes176Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code179_index000 :
    HoloNaturalRow directData (179 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 179 0 250 (sortPair 3 55) 1
  · change directData.holoMaps[179]!.pairNumbers[0]! = 250
    rw [holo_numbers_code179]
    decide
  · exact row_decode_of_list_query directData 250 (sortPair 3 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 55) 0 8 3 3 179
      masks003 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[179]!.signs[0]! = 1
    rw [holo_signs_code179]
    decide
  · exact Or.inl rfl

theorem holo_row_code179_index001 :
    HoloNaturalRow directData (179 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 179 1 1315 (sortPair 23 50) 1
  · change directData.holoMaps[179]!.pairNumbers[1]! = 1315
    rw [holo_numbers_code179]
    decide
  · exact row_decode_of_list_query directData 1315 (sortPair 23 50) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 23 50) 2 2 1 9 179
      masks023 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[179]!.signs[1]! = 1
    rw [holo_signs_code179]
    decide
  · exact Or.inl rfl

theorem holo_row_code179_index002 :
    HoloNaturalRow directData (179 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 179 2 1438 (sortPair 26 47) 1
  · change directData.holoMaps[179]!.pairNumbers[2]! = 1438
    rw [holo_numbers_code179]
    decide
  · exact row_decode_of_list_query directData 1438 (sortPair 26 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 26 47) 2 10 1 1 179
      masks026 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[179]!.signs[2]! = 1
    rw [holo_signs_code179]
    decide
  · exact Or.inl rfl

theorem holo_row_code179_index003 :
    HoloNaturalRow directData (179 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 179 3 1398 (sortPair 25 48) (-1)
  · change directData.holoMaps[179]!.pairNumbers[3]! = 1398
    rw [holo_numbers_code179]
    decide
  · exact row_decode_of_list_query directData 1398 (sortPair 25 48) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 25 48) 10 10 9 1 179
      masks025 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[179]!.signs[3]! = (-1)
    rw [holo_signs_code179]
    decide
  · exact Or.inr rfl

theorem holo_row_code179_index004 :
    HoloNaturalRow directData (179 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 179 4 1357 (sortPair 24 49) (-1)
  · change directData.holoMaps[179]!.pairNumbers[4]! = 1357
    rw [holo_numbers_code179]
    decide
  · exact row_decode_of_list_query directData 1357 (sortPair 24 49) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 24 49) 10 2 9 9 179
      masks024 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[179]!.signs[4]! = (-1)
    rw [holo_signs_code179]
    decide
  · exact Or.inr rfl

theorem holo_row_code179_index005 :
    HoloNaturalRow directData (179 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 179 5 1139 (sortPair 19 56) (-1)
  · change directData.holoMaps[179]!.pairNumbers[5]! = 1139
    rw [holo_numbers_code179]
    decide
  · exact row_decode_of_list_query directData 1139 (sortPair 19 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 19 56) 2 8 1 3 179
      masks019 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[179]!.signs[5]! = (-1)
    rw [holo_signs_code179]
    decide
  · exact Or.inr rfl

theorem holo_row_code179_index006 :
    HoloNaturalRow directData (179 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 179 6 1704 (sortPair 33 54) (-1)
  · change directData.holoMaps[179]!.pairNumbers[6]! = 1704
    rw [holo_numbers_code179]
    decide
  · exact row_decode_of_list_query directData 1704 (sortPair 33 54) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 33 54) 0 10 3 1 179
      masks033 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[179]!.signs[6]! = (-1)
    rw [holo_signs_code179]
    decide
  · exact Or.inr rfl

theorem holo_row_code179_index007 :
    HoloNaturalRow directData (179 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 179 7 1925 (sortPair 40 65) (-1)
  · change directData.holoMaps[179]!.pairNumbers[7]! = 1925
    rw [holo_numbers_code179]
    decide
  · exact row_decode_of_list_query directData 1925 (sortPair 40 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 40 65) 1 8 2 3 179
      masks040 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[179]!.signs[7]! = (-1)
    rw [holo_signs_code179]
    decide
  · exact Or.inr rfl

theorem holo_row_code179_index008 :
    HoloNaturalRow directData (179 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 179 8 2040 (sortPair 45 60) (-1)
  · change directData.holoMaps[179]!.pairNumbers[8]! = 2040
    rw [holo_numbers_code179]
    decide
  · exact row_decode_of_list_query directData 2040 (sortPair 45 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 45 60) 3 2 0 9 179
      masks045 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[179]!.signs[8]! = (-1)
    rw [holo_signs_code179]
    decide
  · exact Or.inr rfl

theorem holo_rows_code179 :
    ∀ i : Fin ((holoCoordinates directData).gram 179).dimension,
      HoloRowSound directData (179 : Fin 256) i := by
  apply holo_rows_of_natural directData 179 9 holo_dimension_code179
  intro j
  fin_cases j
  · exact holo_row_code179_index000
  · exact holo_row_code179_index001
  · exact holo_row_code179_index002
  · exact holo_row_code179_index003
  · exact holo_row_code179_index004
  · exact holo_row_code179_index005
  · exact holo_row_code179_index006
  · exact holo_row_code179_index007
  · exact holo_row_code179_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code179_index000 :
    MixedNaturalRow directData (179 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 179 0 256 (3,55) 1
  · change directData.mixedMaps[179]!.pairNumbers[0]! = 256
    rw [mixed_numbers_code179]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (3,55) 0 8 3 3 179
      masks003 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[179]!.signs[0]! = 1
    rw [mixed_signs_code179]
    decide
  · exact Or.inl rfl

theorem mixed_row_code179_index001 :
    MixedNaturalRow directData (179 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 179 1 1591 (23,50) 1
  · change directData.mixedMaps[179]!.pairNumbers[1]! = 1591
    rw [mixed_numbers_code179]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (23,50) 2 2 1 9 179
      masks023 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[179]!.signs[1]! = 1
    rw [mixed_signs_code179]
    decide
  · exact Or.inl rfl

theorem mixed_row_code179_index002 :
    MixedNaturalRow directData (179 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 179 2 1789 (26,47) 1
  · change directData.mixedMaps[179]!.pairNumbers[2]! = 1789
    rw [mixed_numbers_code179]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (26,47) 2 10 1 1 179
      masks026 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[179]!.signs[2]! = 1
    rw [mixed_signs_code179]
    decide
  · exact Or.inl rfl

theorem mixed_row_code179_index003 :
    MixedNaturalRow directData (179 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 179 3 1723 (25,48) (-1)
  · change directData.mixedMaps[179]!.pairNumbers[3]! = 1723
    rw [mixed_numbers_code179]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (25,48) 10 10 9 1 179
      masks025 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[179]!.signs[3]! = (-1)
    rw [mixed_signs_code179]
    decide
  · exact Or.inr rfl

theorem mixed_row_code179_index004 :
    MixedNaturalRow directData (179 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 179 4 1657 (24,49) (-1)
  · change directData.mixedMaps[179]!.pairNumbers[4]! = 1657
    rw [mixed_numbers_code179]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (24,49) 10 2 9 9 179
      masks024 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[179]!.signs[4]! = (-1)
    rw [mixed_signs_code179]
    decide
  · exact Or.inr rfl

theorem mixed_row_code179_index005 :
    MixedNaturalRow directData (179 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 179 5 1329 (19,56) (-1)
  · change directData.mixedMaps[179]!.pairNumbers[5]! = 1329
    rw [mixed_numbers_code179]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (19,56) 2 8 1 3 179
      masks019 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[179]!.signs[5]! = (-1)
    rw [mixed_signs_code179]
    decide
  · exact Or.inr rfl

theorem mixed_row_code179_index006 :
    MixedNaturalRow directData (179 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 179 6 2265 (33,54) (-1)
  · change directData.mixedMaps[179]!.pairNumbers[6]! = 2265
    rw [mixed_numbers_code179]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (33,54) 0 10 3 1 179
      masks033 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[179]!.signs[6]! = (-1)
    rw [mixed_signs_code179]
    decide
  · exact Or.inr rfl

theorem mixed_row_code179_index007 :
    MixedNaturalRow directData (179 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 179 7 3175 (47,26) 1
  · change directData.mixedMaps[179]!.pairNumbers[7]! = 3175
    rw [mixed_numbers_code179]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (47,26) 1 1 2 10 179
      masks047 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[179]!.signs[7]! = 1
    rw [mixed_signs_code179]
    decide
  · exact Or.inl rfl

theorem mixed_row_code179_index008 :
    MixedNaturalRow directData (179 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 179 8 3373 (50,23) 1
  · change directData.mixedMaps[179]!.pairNumbers[8]! = 3373
    rw [mixed_numbers_code179]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (50,23) 1 9 2 2 179
      masks050 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[179]!.signs[8]! = 1
    rw [mixed_signs_code179]
    decide
  · exact Or.inl rfl

theorem mixed_row_code179_index009 :
    MixedNaturalRow directData (179 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 179 9 3307 (49,24) (-1)
  · change directData.mixedMaps[179]!.pairNumbers[9]! = 3307
    rw [mixed_numbers_code179]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (49,24) 9 9 10 2 179
      masks049 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[179]!.signs[9]! = (-1)
    rw [mixed_signs_code179]
    decide
  · exact Or.inr rfl

theorem mixed_row_code179_index010 :
    MixedNaturalRow directData (179 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 179 10 3241 (48,25) (-1)
  · change directData.mixedMaps[179]!.pairNumbers[10]! = 3241
    rw [mixed_numbers_code179]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (48,25) 9 1 10 10 179
      masks048 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[179]!.signs[10]! = (-1)
    rw [mixed_signs_code179]
    decide
  · exact Or.inr rfl

theorem mixed_row_code179_index011 :
    MixedNaturalRow directData (179 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 179 11 3688 (55,3) 1
  · change directData.mixedMaps[179]!.pairNumbers[11]! = 3688
    rw [mixed_numbers_code179]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (55,3) 3 3 0 8 179
      masks055 masks003 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[179]!.signs[11]! = 1
    rw [mixed_signs_code179]
    decide
  · exact Or.inl rfl

theorem mixed_row_code179_index012 :
    MixedNaturalRow directData (179 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 179 12 3651 (54,33) (-1)
  · change directData.mixedMaps[179]!.pairNumbers[12]! = 3651
    rw [mixed_numbers_code179]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (54,33) 3 1 0 10 179
      masks054 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[179]!.signs[12]! = (-1)
    rw [mixed_signs_code179]
    decide
  · exact Or.inr rfl

theorem mixed_row_code179_index013 :
    MixedNaturalRow directData (179 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 179 13 3771 (56,19) (-1)
  · change directData.mixedMaps[179]!.pairNumbers[13]! = 3771
    rw [mixed_numbers_code179]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (56,19) 1 3 2 8 179
      masks056 masks019 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[179]!.signs[13]! = (-1)
    rw [mixed_signs_code179]
    decide
  · exact Or.inr rfl

theorem mixed_row_code179_index014 :
    MixedNaturalRow directData (179 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 179 14 2745 (40,65) (-1)
  · change directData.mixedMaps[179]!.pairNumbers[14]! = 2745
    rw [mixed_numbers_code179]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (40,65) 1 8 2 3 179
      masks040 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[179]!.signs[14]! = (-1)
    rw [mixed_signs_code179]
    decide
  · exact Or.inr rfl

theorem mixed_row_code179_index015 :
    MixedNaturalRow directData (179 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 179 15 3075 (45,60) (-1)
  · change directData.mixedMaps[179]!.pairNumbers[15]! = 3075
    rw [mixed_numbers_code179]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (45,60) 3 2 0 9 179
      masks045 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[179]!.signs[15]! = (-1)
    rw [mixed_signs_code179]
    decide
  · exact Or.inr rfl

theorem mixed_row_code179_index016 :
    MixedNaturalRow directData (179 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 179 16 4065 (60,45) (-1)
  · change directData.mixedMaps[179]!.pairNumbers[16]! = 4065
    rw [mixed_numbers_code179]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (60,45) 0 9 3 2 179
      masks060 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[179]!.signs[16]! = (-1)
    rw [mixed_signs_code179]
    decide
  · exact Or.inr rfl

theorem mixed_row_code179_index017 :
    MixedNaturalRow directData (179 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 179 17 4395 (65,40) (-1)
  · change directData.mixedMaps[179]!.pairNumbers[17]! = 4395
    rw [mixed_numbers_code179]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (65,40) 2 3 1 8 179
      masks065 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[179]!.signs[17]! = (-1)
    rw [mixed_signs_code179]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code179 :
    ∀ i : Fin ((mixedCoordinates directData).gram 179).dimension,
      MixedRowSound directData (179 : Fin 256) i := by
  apply mixed_rows_of_natural directData 179 18 mixed_dimension_code179
  intro j
  fin_cases j
  · exact mixed_row_code179_index000
  · exact mixed_row_code179_index001
  · exact mixed_row_code179_index002
  · exact mixed_row_code179_index003
  · exact mixed_row_code179_index004
  · exact mixed_row_code179_index005
  · exact mixed_row_code179_index006
  · exact mixed_row_code179_index007
  · exact mixed_row_code179_index008
  · exact mixed_row_code179_index009
  · exact mixed_row_code179_index010
  · exact mixed_row_code179_index011
  · exact mixed_row_code179_index012
  · exact mixed_row_code179_index013
  · exact mixed_row_code179_index014
  · exact mixed_row_code179_index015
  · exact mixed_row_code179_index016
  · exact mixed_row_code179_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data
