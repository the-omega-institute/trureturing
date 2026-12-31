/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/RowsPart07
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/RowsPart07.holo_row_code025_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes016Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code025_index000 :
    HoloNaturalRow directData (25 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 25 0 48 (sortPair 0 48) 1
  · change directData.holoMaps[25]!.pairNumbers[0]! = 48
    rw [holo_numbers_code025]
    decide
  · exact row_decode_of_list_query directData 48 (sortPair 0 48) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 48) 0 0 9 1 25
      masks000 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[25]!.signs[0]! = 1
    rw [holo_signs_code025]
    decide
  · exact Or.inl rfl

theorem holo_row_code025_index001 :
    HoloNaturalRow directData (25 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 25 1 113 (sortPair 1 47) 1
  · change directData.holoMaps[25]!.pairNumbers[1]! = 113
    rw [holo_numbers_code025]
    decide
  · exact row_decode_of_list_query directData 113 (sortPair 1 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 47) 8 0 1 1 25
      masks001 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[25]!.signs[1]! = 1
    rw [holo_signs_code025]
    decide
  · exact Or.inl rfl

theorem holo_row_code025_index002 :
    HoloNaturalRow directData (25 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 25 2 371 (sortPair 5 51) 1
  · change directData.holoMaps[25]!.pairNumbers[2]! = 371
    rw [holo_numbers_code025]
    decide
  · exact row_decode_of_list_query directData 371 (sortPair 5 51) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 51) 12 0 5 1 25
      masks005 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[25]!.signs[2]! = 1
    rw [holo_signs_code025]
    decide
  · exact Or.inl rfl

theorem holo_row_code025_index003 :
    HoloNaturalRow directData (25 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 25 3 610 (sortPair 9 52) 1
  · change directData.holoMaps[25]!.pairNumbers[3]! = 610
    rw [holo_numbers_code025]
    decide
  · exact row_decode_of_list_query directData 610 (sortPair 9 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 9 52) 12 4 5 5 25
      masks009 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[25]!.signs[3]! = 1
    rw [holo_signs_code025]
    decide
  · exact Or.inl rfl

theorem holo_row_code025_index004 :
    HoloNaturalRow directData (25 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 25 4 833 (sortPair 13 53) 1
  · change directData.holoMaps[25]!.pairNumbers[4]! = 833
    rw [holo_numbers_code025]
    decide
  · exact row_decode_of_list_query directData 833 (sortPair 13 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 13 53) 8 4 1 5 25
      masks013 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[25]!.signs[4]! = 1
    rw [holo_signs_code025]
    decide
  · exact Or.inl rfl

theorem holo_row_code025_index005 :
    HoloNaturalRow directData (25 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 25 5 1040 (sortPair 17 54) 1
  · change directData.holoMaps[25]!.pairNumbers[5]! = 1040
    rw [holo_numbers_code025]
    decide
  · exact row_decode_of_list_query directData 1040 (sortPair 17 54) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 17 54) 10 0 3 1 25
      masks017 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[25]!.signs[5]! = 1
    rw [holo_signs_code025]
    decide
  · exact Or.inl rfl

theorem holo_row_code025_index006 :
    HoloNaturalRow directData (25 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 25 6 1363 (sortPair 24 55) 1
  · change directData.holoMaps[25]!.pairNumbers[6]! = 1363
    rw [holo_numbers_code025]
    decide
  · exact row_decode_of_list_query directData 1363 (sortPair 24 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 24 55) 10 2 3 3 25
      masks024 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[25]!.signs[6]! = 1
    rw [holo_signs_code025]
    decide
  · exact Or.inl rfl

theorem holo_row_code025_index007 :
    HoloNaturalRow directData (25 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 25 7 1637 (sortPair 31 56) 1
  · change directData.holoMaps[25]!.pairNumbers[7]! = 1637
    rw [holo_numbers_code025]
    decide
  · exact row_decode_of_list_query directData 1637 (sortPair 31 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 31 56) 8 2 1 3 25
      masks031 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[25]!.signs[7]! = 1
    rw [holo_signs_code025]
    decide
  · exact Or.inl rfl

theorem holo_row_code025_index008 :
    HoloNaturalRow directData (25 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 25 8 181 (sortPair 2 50) 1
  · change directData.holoMaps[25]!.pairNumbers[8]! = 181
    rw [holo_numbers_code025]
    decide
  · exact row_decode_of_list_query directData 181 (sortPair 2 50) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 50) 8 8 1 9 25
      masks002 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[25]!.signs[8]! = 1
    rw [holo_signs_code025]
    decide
  · exact Or.inl rfl

theorem holo_row_code025_index009 :
    HoloNaturalRow directData (25 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 25 9 244 (sortPair 3 49) 1
  · change directData.holoMaps[25]!.pairNumbers[9]! = 244
    rw [holo_numbers_code025]
    decide
  · exact row_decode_of_list_query directData 244 (sortPair 3 49) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 49) 0 8 9 9 25
      masks003 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[25]!.signs[9]! = 1
    rw [holo_signs_code025]
    decide
  · exact Or.inl rfl

theorem holo_row_code025_index010 :
    HoloNaturalRow directData (25 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 25 10 1834 (sortPair 37 58) (-1)
  · change directData.holoMaps[25]!.pairNumbers[10]! = 1834
    rw [holo_numbers_code025]
    decide
  · exact row_decode_of_list_query directData 1834 (sortPair 37 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 37 58) 1 0 8 1 25
      masks037 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[25]!.signs[10]! = (-1)
    rw [holo_signs_code025]
    decide
  · exact Or.inr rfl

theorem holo_row_code025_index011 :
    HoloNaturalRow directData (25 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 25 11 1862 (sortPair 38 57) (-1)
  · change directData.holoMaps[25]!.pairNumbers[11]! = 1862
    rw [holo_numbers_code025]
    decide
  · exact row_decode_of_list_query directData 1862 (sortPair 38 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 38 57) 9 0 0 1 25
      masks038 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[25]!.signs[11]! = (-1)
    rw [holo_signs_code025]
    decide
  · exact Or.inr rfl

theorem holo_row_code025_index012 :
    HoloNaturalRow directData (25 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 25 12 1893 (sortPair 39 60) (-1)
  · change directData.holoMaps[25]!.pairNumbers[12]! = 1893
    rw [holo_numbers_code025]
    decide
  · exact row_decode_of_list_query directData 1893 (sortPair 39 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 39 60) 9 8 0 9 25
      masks039 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[25]!.signs[12]! = (-1)
    rw [holo_signs_code025]
    decide
  · exact Or.inr rfl

theorem holo_row_code025_index013 :
    HoloNaturalRow directData (25 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 25 13 1919 (sortPair 40 59) (-1)
  · change directData.holoMaps[25]!.pairNumbers[13]! = 1919
    rw [holo_numbers_code025]
    decide
  · exact row_decode_of_list_query directData 1919 (sortPair 40 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 40 59) 1 8 8 9 25
      masks040 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[25]!.signs[13]! = (-1)
    rw [holo_signs_code025]
    decide
  · exact Or.inr rfl

theorem holo_rows_code025 :
    ∀ i : Fin ((holoCoordinates directData).gram 25).dimension,
      HoloRowSound directData (25 : Fin 256) i := by
  apply holo_rows_of_natural directData 25 14 holo_dimension_code025
  intro j
  fin_cases j
  · exact holo_row_code025_index000
  · exact holo_row_code025_index001
  · exact holo_row_code025_index002
  · exact holo_row_code025_index003
  · exact holo_row_code025_index004
  · exact holo_row_code025_index005
  · exact holo_row_code025_index006
  · exact holo_row_code025_index007
  · exact holo_row_code025_index008
  · exact holo_row_code025_index009
  · exact holo_row_code025_index010
  · exact holo_row_code025_index011
  · exact holo_row_code025_index012
  · exact holo_row_code025_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code025_index000 :
    MixedNaturalRow directData (25 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 25 0 48 (0,48) 1
  · change directData.mixedMaps[25]!.pairNumbers[0]! = 48
    rw [mixed_numbers_code025]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (0,48) 0 0 9 1 25
      masks000 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[25]!.signs[0]! = 1
    rw [mixed_signs_code025]
    decide
  · exact Or.inl rfl

theorem mixed_row_code025_index001 :
    MixedNaturalRow directData (25 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 25 1 114 (1,47) 1
  · change directData.mixedMaps[25]!.pairNumbers[1]! = 114
    rw [mixed_numbers_code025]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (1,47) 8 0 1 1 25
      masks001 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[25]!.signs[1]! = 1
    rw [mixed_signs_code025]
    decide
  · exact Or.inl rfl

theorem mixed_row_code025_index002 :
    MixedNaturalRow directData (25 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 25 2 386 (5,51) 1
  · change directData.mixedMaps[25]!.pairNumbers[2]! = 386
    rw [mixed_numbers_code025]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (5,51) 12 0 5 1 25
      masks005 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[25]!.signs[2]! = 1
    rw [mixed_signs_code025]
    decide
  · exact Or.inl rfl

theorem mixed_row_code025_index003 :
    MixedNaturalRow directData (25 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 25 3 655 (9,52) 1
  · change directData.mixedMaps[25]!.pairNumbers[3]! = 655
    rw [mixed_numbers_code025]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (9,52) 12 4 5 5 25
      masks009 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[25]!.signs[3]! = 1
    rw [mixed_signs_code025]
    decide
  · exact Or.inl rfl

theorem mixed_row_code025_index004 :
    MixedNaturalRow directData (25 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 25 4 924 (13,53) 1
  · change directData.mixedMaps[25]!.pairNumbers[4]! = 924
    rw [mixed_numbers_code025]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (13,53) 8 4 1 5 25
      masks013 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[25]!.signs[4]! = 1
    rw [mixed_signs_code025]
    decide
  · exact Or.inl rfl

theorem mixed_row_code025_index005 :
    MixedNaturalRow directData (25 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 25 5 1193 (17,54) 1
  · change directData.mixedMaps[25]!.pairNumbers[5]! = 1193
    rw [mixed_numbers_code025]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (17,54) 10 0 3 1 25
      masks017 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[25]!.signs[5]! = 1
    rw [mixed_signs_code025]
    decide
  · exact Or.inl rfl

theorem mixed_row_code025_index006 :
    MixedNaturalRow directData (25 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 25 6 1663 (24,55) 1
  · change directData.mixedMaps[25]!.pairNumbers[6]! = 1663
    rw [mixed_numbers_code025]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (24,55) 10 2 3 3 25
      masks024 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[25]!.signs[6]! = 1
    rw [mixed_signs_code025]
    decide
  · exact Or.inl rfl

theorem mixed_row_code025_index007 :
    MixedNaturalRow directData (25 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 25 7 2133 (31,56) 1
  · change directData.mixedMaps[25]!.pairNumbers[7]! = 2133
    rw [mixed_numbers_code025]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (31,56) 8 2 1 3 25
      masks031 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[25]!.signs[7]! = 1
    rw [mixed_signs_code025]
    decide
  · exact Or.inl rfl

theorem mixed_row_code025_index008 :
    MixedNaturalRow directData (25 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 25 8 184 (2,50) 1
  · change directData.mixedMaps[25]!.pairNumbers[8]! = 184
    rw [mixed_numbers_code025]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (2,50) 8 8 1 9 25
      masks002 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[25]!.signs[8]! = 1
    rw [mixed_signs_code025]
    decide
  · exact Or.inl rfl

theorem mixed_row_code025_index009 :
    MixedNaturalRow directData (25 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 25 9 250 (3,49) 1
  · change directData.mixedMaps[25]!.pairNumbers[9]! = 250
    rw [mixed_numbers_code025]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (3,49) 0 8 9 9 25
      masks003 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[25]!.signs[9]! = 1
    rw [mixed_signs_code025]
    decide
  · exact Or.inl rfl

theorem mixed_row_code025_index010 :
    MixedNaturalRow directData (25 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 25 10 3150 (47,1) 1
  · change directData.mixedMaps[25]!.pairNumbers[10]! = 3150
    rw [mixed_numbers_code025]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (47,1) 1 1 8 0 25
      masks047 masks001 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[25]!.signs[10]! = 1
    rw [mixed_signs_code025]
    decide
  · exact Or.inl rfl

theorem mixed_row_code025_index011 :
    MixedNaturalRow directData (25 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 25 11 3422 (51,5) 1
  · change directData.mixedMaps[25]!.pairNumbers[11]! = 3422
    rw [mixed_numbers_code025]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (51,5) 5 1 12 0 25
      masks051 masks005 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[25]!.signs[11]! = 1
    rw [mixed_signs_code025]
    decide
  · exact Or.inl rfl

theorem mixed_row_code025_index012 :
    MixedNaturalRow directData (25 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 25 12 3493 (52,9) 1
  · change directData.mixedMaps[25]!.pairNumbers[12]! = 3493
    rw [mixed_numbers_code025]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (52,9) 5 5 12 4 25
      masks052 masks009 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[25]!.signs[12]! = 1
    rw [mixed_signs_code025]
    decide
  · exact Or.inl rfl

theorem mixed_row_code025_index013 :
    MixedNaturalRow directData (25 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 25 13 3564 (53,13) 1
  · change directData.mixedMaps[25]!.pairNumbers[13]! = 3564
    rw [mixed_numbers_code025]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (53,13) 1 5 8 4 25
      masks053 masks013 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[25]!.signs[13]! = 1
    rw [mixed_signs_code025]
    decide
  · exact Or.inl rfl

theorem mixed_row_code025_index014 :
    MixedNaturalRow directData (25 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 25 14 3635 (54,17) 1
  · change directData.mixedMaps[25]!.pairNumbers[14]! = 3635
    rw [mixed_numbers_code025]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (54,17) 3 1 10 0 25
      masks054 masks017 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[25]!.signs[14]! = 1
    rw [mixed_signs_code025]
    decide
  · exact Or.inl rfl

theorem mixed_row_code025_index015 :
    MixedNaturalRow directData (25 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 25 15 3709 (55,24) 1
  · change directData.mixedMaps[25]!.pairNumbers[15]! = 3709
    rw [mixed_numbers_code025]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (55,24) 3 3 10 2 25
      masks055 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[25]!.signs[15]! = 1
    rw [mixed_signs_code025]
    decide
  · exact Or.inl rfl

theorem mixed_row_code025_index016 :
    MixedNaturalRow directData (25 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 25 16 3783 (56,31) 1
  · change directData.mixedMaps[25]!.pairNumbers[16]! = 3783
    rw [mixed_numbers_code025]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (56,31) 1 3 8 2 25
      masks056 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[25]!.signs[16]! = 1
    rw [mixed_signs_code025]
    decide
  · exact Or.inl rfl

theorem mixed_row_code025_index017 :
    MixedNaturalRow directData (25 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 25 17 3216 (48,0) 1
  · change directData.mixedMaps[25]!.pairNumbers[17]! = 3216
    rw [mixed_numbers_code025]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (48,0) 9 1 0 0 25
      masks048 masks000 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[25]!.signs[17]! = 1
    rw [mixed_signs_code025]
    decide
  · exact Or.inl rfl

theorem mixed_row_code025_index018 :
    MixedNaturalRow directData (25 : Fin 256) 18 := by
  apply mixed_natural_row_of_queries directData 25 18 3286 (49,3) 1
  · change directData.mixedMaps[25]!.pairNumbers[18]! = 3286
    rw [mixed_numbers_code025]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (49,3) 9 9 0 8 25
      masks049 masks003 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[25]!.signs[18]! = 1
    rw [mixed_signs_code025]
    decide
  · exact Or.inl rfl

theorem mixed_row_code025_index019 :
    MixedNaturalRow directData (25 : Fin 256) 19 := by
  apply mixed_natural_row_of_queries directData 25 19 3352 (50,2) 1
  · change directData.mixedMaps[25]!.pairNumbers[19]! = 3352
    rw [mixed_numbers_code025]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (50,2) 1 9 8 8 25
      masks050 masks002 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[25]!.signs[19]! = 1
    rw [mixed_signs_code025]
    decide
  · exact Or.inl rfl

theorem mixed_row_code025_index020 :
    MixedNaturalRow directData (25 : Fin 256) 20 := by
  apply mixed_natural_row_of_queries directData 25 20 2537 (37,58) (-1)
  · change directData.mixedMaps[25]!.pairNumbers[20]! = 2537
    rw [mixed_numbers_code025]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (37,58) 1 0 8 1 25
      masks037 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[25]!.signs[20]! = (-1)
    rw [mixed_signs_code025]
    decide
  · exact Or.inr rfl

theorem mixed_row_code025_index021 :
    MixedNaturalRow directData (25 : Fin 256) 21 := by
  apply mixed_natural_row_of_queries directData 25 21 2603 (38,57) (-1)
  · change directData.mixedMaps[25]!.pairNumbers[21]! = 2603
    rw [mixed_numbers_code025]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (38,57) 9 0 0 1 25
      masks038 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[25]!.signs[21]! = (-1)
    rw [mixed_signs_code025]
    decide
  · exact Or.inr rfl

theorem mixed_row_code025_index022 :
    MixedNaturalRow directData (25 : Fin 256) 22 := by
  apply mixed_natural_row_of_queries directData 25 22 2673 (39,60) (-1)
  · change directData.mixedMaps[25]!.pairNumbers[22]! = 2673
    rw [mixed_numbers_code025]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (39,60) 9 8 0 9 25
      masks039 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[25]!.signs[22]! = (-1)
    rw [mixed_signs_code025]
    decide
  · exact Or.inr rfl

theorem mixed_row_code025_index023 :
    MixedNaturalRow directData (25 : Fin 256) 23 := by
  apply mixed_natural_row_of_queries directData 25 23 2739 (40,59) (-1)
  · change directData.mixedMaps[25]!.pairNumbers[23]! = 2739
    rw [mixed_numbers_code025]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (40,59) 1 8 8 9 25
      masks040 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[25]!.signs[23]! = (-1)
    rw [mixed_signs_code025]
    decide
  · exact Or.inr rfl

theorem mixed_row_code025_index024 :
    MixedNaturalRow directData (25 : Fin 256) 24 := by
  apply mixed_natural_row_of_queries directData 25 24 3857 (57,38) (-1)
  · change directData.mixedMaps[25]!.pairNumbers[24]! = 3857
    rw [mixed_numbers_code025]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (57,38) 0 1 9 0 25
      masks057 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[25]!.signs[24]! = (-1)
    rw [mixed_signs_code025]
    decide
  · exact Or.inr rfl

theorem mixed_row_code025_index025 :
    MixedNaturalRow directData (25 : Fin 256) 25 := by
  apply mixed_natural_row_of_queries directData 25 25 3923 (58,37) (-1)
  · change directData.mixedMaps[25]!.pairNumbers[25]! = 3923
    rw [mixed_numbers_code025]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (58,37) 8 1 1 0 25
      masks058 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[25]!.signs[25]! = (-1)
    rw [mixed_signs_code025]
    decide
  · exact Or.inr rfl

theorem mixed_row_code025_index026 :
    MixedNaturalRow directData (25 : Fin 256) 26 := by
  apply mixed_natural_row_of_queries directData 25 26 3993 (59,40) (-1)
  · change directData.mixedMaps[25]!.pairNumbers[26]! = 3993
    rw [mixed_numbers_code025]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (59,40) 8 9 1 8 25
      masks059 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[25]!.signs[26]! = (-1)
    rw [mixed_signs_code025]
    decide
  · exact Or.inr rfl

theorem mixed_row_code025_index027 :
    MixedNaturalRow directData (25 : Fin 256) 27 := by
  apply mixed_natural_row_of_queries directData 25 27 4059 (60,39) (-1)
  · change directData.mixedMaps[25]!.pairNumbers[27]! = 4059
    rw [mixed_numbers_code025]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (60,39) 0 9 9 8 25
      masks060 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[25]!.signs[27]! = (-1)
    rw [mixed_signs_code025]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code025 :
    ∀ i : Fin ((mixedCoordinates directData).gram 25).dimension,
      MixedRowSound directData (25 : Fin 256) i := by
  apply mixed_rows_of_natural directData 25 28 mixed_dimension_code025
  intro j
  fin_cases j
  · exact mixed_row_code025_index000
  · exact mixed_row_code025_index001
  · exact mixed_row_code025_index002
  · exact mixed_row_code025_index003
  · exact mixed_row_code025_index004
  · exact mixed_row_code025_index005
  · exact mixed_row_code025_index006
  · exact mixed_row_code025_index007
  · exact mixed_row_code025_index008
  · exact mixed_row_code025_index009
  · exact mixed_row_code025_index010
  · exact mixed_row_code025_index011
  · exact mixed_row_code025_index012
  · exact mixed_row_code025_index013
  · exact mixed_row_code025_index014
  · exact mixed_row_code025_index015
  · exact mixed_row_code025_index016
  · exact mixed_row_code025_index017
  · exact mixed_row_code025_index018
  · exact mixed_row_code025_index019
  · exact mixed_row_code025_index020
  · exact mixed_row_code025_index021
  · exact mixed_row_code025_index022
  · exact mixed_row_code025_index023
  · exact mixed_row_code025_index024
  · exact mixed_row_code025_index025
  · exact mixed_row_code025_index026
  · exact mixed_row_code025_index027

end PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data
