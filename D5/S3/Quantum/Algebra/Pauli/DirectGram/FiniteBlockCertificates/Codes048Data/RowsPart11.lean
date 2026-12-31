/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/RowsPart11
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/RowsPart11.holo_row_code059_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes048Data.FactsPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code059_index000 :
    HoloNaturalRow directData (59 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 59 0 121 (sortPair 1 55) 1
  · change directData.holoMaps[59]!.pairNumbers[0]! = 121
    rw [holo_numbers_code059]
    decide
  · exact row_decode_of_list_query directData 121 (sortPair 1 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 55) 8 0 3 3 59
      masks001 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[59]!.signs[0]! = 1
    rw [holo_signs_code059]
    decide
  · exact Or.inl rfl

theorem holo_row_code059_index001 :
    HoloNaturalRow directData (59 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 59 1 1313 (sortPair 23 48) 1
  · change directData.holoMaps[59]!.pairNumbers[1]! = 1313
    rw [holo_numbers_code059]
    decide
  · exact row_decode_of_list_query directData 1313 (sortPair 23 48) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 23 48) 2 2 9 1 59
      masks023 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[59]!.signs[1]! = 1
    rw [holo_signs_code059]
    decide
  · exact Or.inl rfl

theorem holo_row_code059_index002 :
    HoloNaturalRow directData (59 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 59 2 1355 (sortPair 24 47) 1
  · change directData.holoMaps[59]!.pairNumbers[2]! = 1355
    rw [holo_numbers_code059]
    decide
  · exact row_decode_of_list_query directData 1355 (sortPair 24 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 24 47) 10 2 1 1 59
      masks024 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[59]!.signs[2]! = 1
    rw [holo_signs_code059]
    decide
  · exact Or.inl rfl

theorem holo_row_code059_index003 :
    HoloNaturalRow directData (59 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 59 3 1400 (sortPair 25 50) 1
  · change directData.holoMaps[59]!.pairNumbers[3]! = 1400
    rw [holo_numbers_code059]
    decide
  · exact row_decode_of_list_query directData 1400 (sortPair 25 50) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 25 50) 10 10 1 9 59
      masks025 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[59]!.signs[3]! = 1
    rw [holo_signs_code059]
    decide
  · exact Or.inl rfl

theorem holo_row_code059_index004 :
    HoloNaturalRow directData (59 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 59 4 1440 (sortPair 26 49) 1
  · change directData.holoMaps[59]!.pairNumbers[4]! = 1440
    rw [holo_numbers_code059]
    decide
  · exact row_decode_of_list_query directData 1440 (sortPair 26 49) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 26 49) 2 10 9 9 59
      masks026 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[59]!.signs[4]! = 1
    rw [holo_signs_code059]
    decide
  · exact Or.inl rfl

theorem holo_row_code059_index005 :
    HoloNaturalRow directData (59 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 59 5 1042 (sortPair 17 56) (-1)
  · change directData.holoMaps[59]!.pairNumbers[5]! = 1042
    rw [holo_numbers_code059]
    decide
  · exact row_decode_of_list_query directData 1042 (sortPair 17 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 17 56) 10 0 1 3 59
      masks017 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[59]!.signs[5]! = (-1)
    rw [holo_signs_code059]
    decide
  · exact Or.inr rfl

theorem holo_row_code059_index006 :
    HoloNaturalRow directData (59 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 59 6 1635 (sortPair 31 54) (-1)
  · change directData.holoMaps[59]!.pairNumbers[6]! = 1635
    rw [holo_numbers_code059]
    decide
  · exact row_decode_of_list_query directData 1635 (sortPair 31 54) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 31 54) 8 2 3 1 59
      masks031 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[59]!.signs[6]! = (-1)
    rw [holo_signs_code059]
    decide
  · exact Or.inr rfl

theorem holo_row_code059_index007 :
    HoloNaturalRow directData (59 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 59 7 1870 (sortPair 38 65) (-1)
  · change directData.holoMaps[59]!.pairNumbers[7]! = 1870
    rw [holo_numbers_code059]
    decide
  · exact row_decode_of_list_query directData 1870 (sortPair 38 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 38 65) 9 0 2 3 59
      masks038 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[59]!.signs[7]! = (-1)
    rw [holo_signs_code059]
    decide
  · exact Or.inr rfl

theorem holo_row_code059_index008 :
    HoloNaturalRow directData (59 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 59 8 2038 (sortPair 45 58) (-1)
  · change directData.holoMaps[59]!.pairNumbers[8]! = 2038
    rw [holo_numbers_code059]
    decide
  · exact row_decode_of_list_query directData 2038 (sortPair 45 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 45 58) 3 2 8 1 59
      masks045 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[59]!.signs[8]! = (-1)
    rw [holo_signs_code059]
    decide
  · exact Or.inr rfl

theorem holo_rows_code059 :
    ∀ i : Fin ((holoCoordinates directData).gram 59).dimension,
      HoloRowSound directData (59 : Fin 256) i := by
  apply holo_rows_of_natural directData 59 9 holo_dimension_code059
  intro j
  fin_cases j
  · exact holo_row_code059_index000
  · exact holo_row_code059_index001
  · exact holo_row_code059_index002
  · exact holo_row_code059_index003
  · exact holo_row_code059_index004
  · exact holo_row_code059_index005
  · exact holo_row_code059_index006
  · exact holo_row_code059_index007
  · exact holo_row_code059_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code059_index000 :
    MixedNaturalRow directData (59 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 59 0 122 (1,55) 1
  · change directData.mixedMaps[59]!.pairNumbers[0]! = 122
    rw [mixed_numbers_code059]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (1,55) 8 0 3 3 59
      masks001 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[59]!.signs[0]! = 1
    rw [mixed_signs_code059]
    decide
  · exact Or.inl rfl

theorem mixed_row_code059_index001 :
    MixedNaturalRow directData (59 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 59 1 1589 (23,48) 1
  · change directData.mixedMaps[59]!.pairNumbers[1]! = 1589
    rw [mixed_numbers_code059]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (23,48) 2 2 9 1 59
      masks023 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[59]!.signs[1]! = 1
    rw [mixed_signs_code059]
    decide
  · exact Or.inl rfl

theorem mixed_row_code059_index002 :
    MixedNaturalRow directData (59 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 59 2 1655 (24,47) 1
  · change directData.mixedMaps[59]!.pairNumbers[2]! = 1655
    rw [mixed_numbers_code059]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (24,47) 10 2 1 1 59
      masks024 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[59]!.signs[2]! = 1
    rw [mixed_signs_code059]
    decide
  · exact Or.inl rfl

theorem mixed_row_code059_index003 :
    MixedNaturalRow directData (59 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 59 3 1725 (25,50) 1
  · change directData.mixedMaps[59]!.pairNumbers[3]! = 1725
    rw [mixed_numbers_code059]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (25,50) 10 10 1 9 59
      masks025 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[59]!.signs[3]! = 1
    rw [mixed_signs_code059]
    decide
  · exact Or.inl rfl

theorem mixed_row_code059_index004 :
    MixedNaturalRow directData (59 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 59 4 1791 (26,49) 1
  · change directData.mixedMaps[59]!.pairNumbers[4]! = 1791
    rw [mixed_numbers_code059]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (26,49) 2 10 9 9 59
      masks026 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[59]!.signs[4]! = 1
    rw [mixed_signs_code059]
    decide
  · exact Or.inl rfl

theorem mixed_row_code059_index005 :
    MixedNaturalRow directData (59 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 59 5 1195 (17,56) (-1)
  · change directData.mixedMaps[59]!.pairNumbers[5]! = 1195
    rw [mixed_numbers_code059]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (17,56) 10 0 1 3 59
      masks017 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[59]!.signs[5]! = (-1)
    rw [mixed_signs_code059]
    decide
  · exact Or.inr rfl

theorem mixed_row_code059_index006 :
    MixedNaturalRow directData (59 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 59 6 2131 (31,54) (-1)
  · change directData.mixedMaps[59]!.pairNumbers[6]! = 2131
    rw [mixed_numbers_code059]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (31,54) 8 2 3 1 59
      masks031 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[59]!.signs[6]! = (-1)
    rw [mixed_signs_code059]
    decide
  · exact Or.inr rfl

theorem mixed_row_code059_index007 :
    MixedNaturalRow directData (59 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 59 7 3173 (47,24) 1
  · change directData.mixedMaps[59]!.pairNumbers[7]! = 3173
    rw [mixed_numbers_code059]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (47,24) 1 1 10 2 59
      masks047 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[59]!.signs[7]! = 1
    rw [mixed_signs_code059]
    decide
  · exact Or.inl rfl

theorem mixed_row_code059_index008 :
    MixedNaturalRow directData (59 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 59 8 3239 (48,23) 1
  · change directData.mixedMaps[59]!.pairNumbers[8]! = 3239
    rw [mixed_numbers_code059]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (48,23) 9 1 2 2 59
      masks048 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[59]!.signs[8]! = 1
    rw [mixed_signs_code059]
    decide
  · exact Or.inl rfl

theorem mixed_row_code059_index009 :
    MixedNaturalRow directData (59 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 59 9 3309 (49,26) 1
  · change directData.mixedMaps[59]!.pairNumbers[9]! = 3309
    rw [mixed_numbers_code059]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (49,26) 9 9 2 10 59
      masks049 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[59]!.signs[9]! = 1
    rw [mixed_signs_code059]
    decide
  · exact Or.inl rfl

theorem mixed_row_code059_index010 :
    MixedNaturalRow directData (59 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 59 10 3375 (50,25) 1
  · change directData.mixedMaps[59]!.pairNumbers[10]! = 3375
    rw [mixed_numbers_code059]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (50,25) 1 9 10 10 59
      masks050 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[59]!.signs[10]! = 1
    rw [mixed_signs_code059]
    decide
  · exact Or.inl rfl

theorem mixed_row_code059_index011 :
    MixedNaturalRow directData (59 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 59 11 3686 (55,1) 1
  · change directData.mixedMaps[59]!.pairNumbers[11]! = 3686
    rw [mixed_numbers_code059]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (55,1) 3 3 8 0 59
      masks055 masks001 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[59]!.signs[11]! = 1
    rw [mixed_signs_code059]
    decide
  · exact Or.inl rfl

theorem mixed_row_code059_index012 :
    MixedNaturalRow directData (59 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 59 12 3649 (54,31) (-1)
  · change directData.mixedMaps[59]!.pairNumbers[12]! = 3649
    rw [mixed_numbers_code059]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (54,31) 3 1 8 2 59
      masks054 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[59]!.signs[12]! = (-1)
    rw [mixed_signs_code059]
    decide
  · exact Or.inr rfl

theorem mixed_row_code059_index013 :
    MixedNaturalRow directData (59 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 59 13 3769 (56,17) (-1)
  · change directData.mixedMaps[59]!.pairNumbers[13]! = 3769
    rw [mixed_numbers_code059]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (56,17) 1 3 10 0 59
      masks056 masks017 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[59]!.signs[13]! = (-1)
    rw [mixed_signs_code059]
    decide
  · exact Or.inr rfl

theorem mixed_row_code059_index014 :
    MixedNaturalRow directData (59 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 59 14 2611 (38,65) (-1)
  · change directData.mixedMaps[59]!.pairNumbers[14]! = 2611
    rw [mixed_numbers_code059]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (38,65) 9 0 2 3 59
      masks038 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[59]!.signs[14]! = (-1)
    rw [mixed_signs_code059]
    decide
  · exact Or.inr rfl

theorem mixed_row_code059_index015 :
    MixedNaturalRow directData (59 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 59 15 3073 (45,58) (-1)
  · change directData.mixedMaps[59]!.pairNumbers[15]! = 3073
    rw [mixed_numbers_code059]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (45,58) 3 2 8 1 59
      masks045 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[59]!.signs[15]! = (-1)
    rw [mixed_signs_code059]
    decide
  · exact Or.inr rfl

theorem mixed_row_code059_index016 :
    MixedNaturalRow directData (59 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 59 16 3931 (58,45) (-1)
  · change directData.mixedMaps[59]!.pairNumbers[16]! = 3931
    rw [mixed_numbers_code059]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (58,45) 8 1 3 2 59
      masks058 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[59]!.signs[16]! = (-1)
    rw [mixed_signs_code059]
    decide
  · exact Or.inr rfl

theorem mixed_row_code059_index017 :
    MixedNaturalRow directData (59 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 59 17 4393 (65,38) (-1)
  · change directData.mixedMaps[59]!.pairNumbers[17]! = 4393
    rw [mixed_numbers_code059]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (65,38) 2 3 9 0 59
      masks065 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[59]!.signs[17]! = (-1)
    rw [mixed_signs_code059]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code059 :
    ∀ i : Fin ((mixedCoordinates directData).gram 59).dimension,
      MixedRowSound directData (59 : Fin 256) i := by
  apply mixed_rows_of_natural directData 59 18 mixed_dimension_code059
  intro j
  fin_cases j
  · exact mixed_row_code059_index000
  · exact mixed_row_code059_index001
  · exact mixed_row_code059_index002
  · exact mixed_row_code059_index003
  · exact mixed_row_code059_index004
  · exact mixed_row_code059_index005
  · exact mixed_row_code059_index006
  · exact mixed_row_code059_index007
  · exact mixed_row_code059_index008
  · exact mixed_row_code059_index009
  · exact mixed_row_code059_index010
  · exact mixed_row_code059_index011
  · exact mixed_row_code059_index012
  · exact mixed_row_code059_index013
  · exact mixed_row_code059_index014
  · exact mixed_row_code059_index015
  · exact mixed_row_code059_index016
  · exact mixed_row_code059_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data
