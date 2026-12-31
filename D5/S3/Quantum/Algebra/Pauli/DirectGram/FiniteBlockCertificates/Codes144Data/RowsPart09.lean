/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/RowsPart09
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/RowsPart09.holo_row_code153_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes144Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code153_index000 :
    HoloNaturalRow directData (153 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 153 0 49 (sortPair 0 49) 1
  · change directData.holoMaps[153]!.pairNumbers[0]! = 49
    rw [holo_numbers_code153]
    decide
  · exact row_decode_of_list_query directData 49 (sortPair 0 49) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 49) 0 0 9 9 153
      masks000 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[153]!.signs[0]! = 1
    rw [holo_signs_code153]
    decide
  · exact Or.inl rfl

theorem holo_row_code153_index001 :
    HoloNaturalRow directData (153 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 153 1 178 (sortPair 2 47) 1
  · change directData.holoMaps[153]!.pairNumbers[1]! = 178
    rw [holo_numbers_code153]
    decide
  · exact row_decode_of_list_query directData 178 (sortPair 2 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 47) 8 8 1 1 153
      masks002 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[153]!.signs[1]! = 1
    rw [holo_signs_code153]
    decide
  · exact Or.inl rfl

theorem holo_row_code153_index002 :
    HoloNaturalRow directData (153 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 153 2 432 (sortPair 6 51) 1
  · change directData.holoMaps[153]!.pairNumbers[2]! = 432
    rw [holo_numbers_code153]
    decide
  · exact row_decode_of_list_query directData 432 (sortPair 6 51) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 51) 12 8 5 1 153
      masks006 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[153]!.signs[2]! = 1
    rw [holo_signs_code153]
    decide
  · exact Or.inl rfl

theorem holo_row_code153_index003 :
    HoloNaturalRow directData (153 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 153 3 667 (sortPair 10 52) 1
  · change directData.holoMaps[153]!.pairNumbers[3]! = 667
    rw [holo_numbers_code153]
    decide
  · exact row_decode_of_list_query directData 667 (sortPair 10 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 52) 12 12 5 5 153
      masks010 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[153]!.signs[3]! = 1
    rw [holo_signs_code153]
    decide
  · exact Or.inl rfl

theorem holo_row_code153_index004 :
    HoloNaturalRow directData (153 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 153 4 886 (sortPair 14 53) 1
  · change directData.holoMaps[153]!.pairNumbers[4]! = 886
    rw [holo_numbers_code153]
    decide
  · exact row_decode_of_list_query directData 886 (sortPair 14 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 53) 8 12 1 5 153
      masks014 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[153]!.signs[4]! = 1
    rw [holo_signs_code153]
    decide
  · exact Or.inl rfl

theorem holo_row_code153_index005 :
    HoloNaturalRow directData (153 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 153 5 1089 (sortPair 18 54) 1
  · change directData.holoMaps[153]!.pairNumbers[5]! = 1089
    rw [holo_numbers_code153]
    decide
  · exact row_decode_of_list_query directData 1089 (sortPair 18 54) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 18 54) 10 8 3 1 153
      masks018 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[153]!.signs[5]! = 1
    rw [holo_signs_code153]
    decide
  · exact Or.inl rfl

theorem holo_row_code153_index006 :
    HoloNaturalRow directData (153 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 153 6 1405 (sortPair 25 55) 1
  · change directData.holoMaps[153]!.pairNumbers[6]! = 1405
    rw [holo_numbers_code153]
    decide
  · exact row_decode_of_list_query directData 1405 (sortPair 25 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 25 55) 10 10 3 3 153
      masks025 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[153]!.signs[6]! = 1
    rw [holo_signs_code153]
    decide
  · exact Or.inl rfl

theorem holo_row_code153_index007 :
    HoloNaturalRow directData (153 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 153 7 1672 (sortPair 32 56) 1
  · change directData.holoMaps[153]!.pairNumbers[7]! = 1672
    rw [holo_numbers_code153]
    decide
  · exact row_decode_of_list_query directData 1672 (sortPair 32 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 32 56) 8 10 1 3 153
      masks032 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[153]!.signs[7]! = 1
    rw [holo_signs_code153]
    decide
  · exact Or.inl rfl

theorem holo_row_code153_index008 :
    HoloNaturalRow directData (153 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 153 8 116 (sortPair 1 50) (-1)
  · change directData.holoMaps[153]!.pairNumbers[8]! = 116
    rw [holo_numbers_code153]
    decide
  · exact row_decode_of_list_query directData 116 (sortPair 1 50) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 50) 8 0 1 9 153
      masks001 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[153]!.signs[8]! = (-1)
    rw [holo_signs_code153]
    decide
  · exact Or.inr rfl

theorem holo_row_code153_index009 :
    HoloNaturalRow directData (153 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 153 9 243 (sortPair 3 48) (-1)
  · change directData.holoMaps[153]!.pairNumbers[9]! = 243
    rw [holo_numbers_code153]
    decide
  · exact row_decode_of_list_query directData 243 (sortPair 3 48) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 48) 0 8 9 1 153
      masks003 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[153]!.signs[9]! = (-1)
    rw [holo_signs_code153]
    decide
  · exact Or.inr rfl

theorem holo_row_code153_index010 :
    HoloNaturalRow directData (153 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 153 10 1835 (sortPair 37 59) (-1)
  · change directData.holoMaps[153]!.pairNumbers[10]! = 1835
    rw [holo_numbers_code153]
    decide
  · exact row_decode_of_list_query directData 1835 (sortPair 37 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 37 59) 1 0 8 9 153
      masks037 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[153]!.signs[10]! = (-1)
    rw [holo_signs_code153]
    decide
  · exact Or.inr rfl

theorem holo_row_code153_index011 :
    HoloNaturalRow directData (153 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 153 11 1890 (sortPair 39 57) (-1)
  · change directData.holoMaps[153]!.pairNumbers[11]! = 1890
    rw [holo_numbers_code153]
    decide
  · exact row_decode_of_list_query directData 1890 (sortPair 39 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 39 57) 9 8 0 1 153
      masks039 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[153]!.signs[11]! = (-1)
    rw [holo_signs_code153]
    decide
  · exact Or.inr rfl

theorem holo_row_code153_index012 :
    HoloNaturalRow directData (153 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 153 12 1865 (sortPair 38 60) 1
  · change directData.holoMaps[153]!.pairNumbers[12]! = 1865
    rw [holo_numbers_code153]
    decide
  · exact row_decode_of_list_query directData 1865 (sortPair 38 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 38 60) 9 0 0 9 153
      masks038 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[153]!.signs[12]! = 1
    rw [holo_signs_code153]
    decide
  · exact Or.inl rfl

theorem holo_row_code153_index013 :
    HoloNaturalRow directData (153 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 153 13 1918 (sortPair 40 58) 1
  · change directData.holoMaps[153]!.pairNumbers[13]! = 1918
    rw [holo_numbers_code153]
    decide
  · exact row_decode_of_list_query directData 1918 (sortPair 40 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 40 58) 1 8 8 1 153
      masks040 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[153]!.signs[13]! = 1
    rw [holo_signs_code153]
    decide
  · exact Or.inl rfl

theorem holo_rows_code153 :
    ∀ i : Fin ((holoCoordinates directData).gram 153).dimension,
      HoloRowSound directData (153 : Fin 256) i := by
  apply holo_rows_of_natural directData 153 14 holo_dimension_code153
  intro j
  fin_cases j
  · exact holo_row_code153_index000
  · exact holo_row_code153_index001
  · exact holo_row_code153_index002
  · exact holo_row_code153_index003
  · exact holo_row_code153_index004
  · exact holo_row_code153_index005
  · exact holo_row_code153_index006
  · exact holo_row_code153_index007
  · exact holo_row_code153_index008
  · exact holo_row_code153_index009
  · exact holo_row_code153_index010
  · exact holo_row_code153_index011
  · exact holo_row_code153_index012
  · exact holo_row_code153_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code153_index000 :
    MixedNaturalRow directData (153 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 153 0 49 (0,49) 1
  · change directData.mixedMaps[153]!.pairNumbers[0]! = 49
    rw [mixed_numbers_code153]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (0,49) 0 0 9 9 153
      masks000 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[153]!.signs[0]! = 1
    rw [mixed_signs_code153]
    decide
  · exact Or.inl rfl

theorem mixed_row_code153_index001 :
    MixedNaturalRow directData (153 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 153 1 181 (2,47) 1
  · change directData.mixedMaps[153]!.pairNumbers[1]! = 181
    rw [mixed_numbers_code153]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (2,47) 8 8 1 1 153
      masks002 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[153]!.signs[1]! = 1
    rw [mixed_signs_code153]
    decide
  · exact Or.inl rfl

theorem mixed_row_code153_index002 :
    MixedNaturalRow directData (153 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 153 2 453 (6,51) 1
  · change directData.mixedMaps[153]!.pairNumbers[2]! = 453
    rw [mixed_numbers_code153]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (6,51) 12 8 5 1 153
      masks006 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[153]!.signs[2]! = 1
    rw [mixed_signs_code153]
    decide
  · exact Or.inl rfl

theorem mixed_row_code153_index003 :
    MixedNaturalRow directData (153 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 153 3 722 (10,52) 1
  · change directData.mixedMaps[153]!.pairNumbers[3]! = 722
    rw [mixed_numbers_code153]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (10,52) 12 12 5 5 153
      masks010 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[153]!.signs[3]! = 1
    rw [mixed_signs_code153]
    decide
  · exact Or.inl rfl

theorem mixed_row_code153_index004 :
    MixedNaturalRow directData (153 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 153 4 991 (14,53) 1
  · change directData.mixedMaps[153]!.pairNumbers[4]! = 991
    rw [mixed_numbers_code153]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (14,53) 8 12 1 5 153
      masks014 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[153]!.signs[4]! = 1
    rw [mixed_signs_code153]
    decide
  · exact Or.inl rfl

theorem mixed_row_code153_index005 :
    MixedNaturalRow directData (153 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 153 5 1260 (18,54) 1
  · change directData.mixedMaps[153]!.pairNumbers[5]! = 1260
    rw [mixed_numbers_code153]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (18,54) 10 8 3 1 153
      masks018 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[153]!.signs[5]! = 1
    rw [mixed_signs_code153]
    decide
  · exact Or.inl rfl

theorem mixed_row_code153_index006 :
    MixedNaturalRow directData (153 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 153 6 1730 (25,55) 1
  · change directData.mixedMaps[153]!.pairNumbers[6]! = 1730
    rw [mixed_numbers_code153]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (25,55) 10 10 3 3 153
      masks025 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[153]!.signs[6]! = 1
    rw [mixed_signs_code153]
    decide
  · exact Or.inl rfl

theorem mixed_row_code153_index007 :
    MixedNaturalRow directData (153 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 153 7 2200 (32,56) 1
  · change directData.mixedMaps[153]!.pairNumbers[7]! = 2200
    rw [mixed_numbers_code153]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (32,56) 8 10 1 3 153
      masks032 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[153]!.signs[7]! = 1
    rw [mixed_signs_code153]
    decide
  · exact Or.inl rfl

theorem mixed_row_code153_index008 :
    MixedNaturalRow directData (153 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 153 8 117 (1,50) (-1)
  · change directData.mixedMaps[153]!.pairNumbers[8]! = 117
    rw [mixed_numbers_code153]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (1,50) 8 0 1 9 153
      masks001 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[153]!.signs[8]! = (-1)
    rw [mixed_signs_code153]
    decide
  · exact Or.inr rfl

theorem mixed_row_code153_index009 :
    MixedNaturalRow directData (153 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 153 9 249 (3,48) (-1)
  · change directData.mixedMaps[153]!.pairNumbers[9]! = 249
    rw [mixed_numbers_code153]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (3,48) 0 8 9 1 153
      masks003 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[153]!.signs[9]! = (-1)
    rw [mixed_signs_code153]
    decide
  · exact Or.inr rfl

theorem mixed_row_code153_index010 :
    MixedNaturalRow directData (153 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 153 10 3151 (47,2) 1
  · change directData.mixedMaps[153]!.pairNumbers[10]! = 3151
    rw [mixed_numbers_code153]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (47,2) 1 1 8 8 153
      masks047 masks002 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[153]!.signs[10]! = 1
    rw [mixed_signs_code153]
    decide
  · exact Or.inl rfl

theorem mixed_row_code153_index011 :
    MixedNaturalRow directData (153 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 153 11 3423 (51,6) 1
  · change directData.mixedMaps[153]!.pairNumbers[11]! = 3423
    rw [mixed_numbers_code153]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (51,6) 5 1 12 8 153
      masks051 masks006 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[153]!.signs[11]! = 1
    rw [mixed_signs_code153]
    decide
  · exact Or.inl rfl

theorem mixed_row_code153_index012 :
    MixedNaturalRow directData (153 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 153 12 3494 (52,10) 1
  · change directData.mixedMaps[153]!.pairNumbers[12]! = 3494
    rw [mixed_numbers_code153]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (52,10) 5 5 12 12 153
      masks052 masks010 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[153]!.signs[12]! = 1
    rw [mixed_signs_code153]
    decide
  · exact Or.inl rfl

theorem mixed_row_code153_index013 :
    MixedNaturalRow directData (153 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 153 13 3565 (53,14) 1
  · change directData.mixedMaps[153]!.pairNumbers[13]! = 3565
    rw [mixed_numbers_code153]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (53,14) 1 5 8 12 153
      masks053 masks014 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[153]!.signs[13]! = 1
    rw [mixed_signs_code153]
    decide
  · exact Or.inl rfl

theorem mixed_row_code153_index014 :
    MixedNaturalRow directData (153 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 153 14 3636 (54,18) 1
  · change directData.mixedMaps[153]!.pairNumbers[14]! = 3636
    rw [mixed_numbers_code153]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (54,18) 3 1 10 8 153
      masks054 masks018 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[153]!.signs[14]! = 1
    rw [mixed_signs_code153]
    decide
  · exact Or.inl rfl

theorem mixed_row_code153_index015 :
    MixedNaturalRow directData (153 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 153 15 3710 (55,25) 1
  · change directData.mixedMaps[153]!.pairNumbers[15]! = 3710
    rw [mixed_numbers_code153]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (55,25) 3 3 10 10 153
      masks055 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[153]!.signs[15]! = 1
    rw [mixed_signs_code153]
    decide
  · exact Or.inl rfl

theorem mixed_row_code153_index016 :
    MixedNaturalRow directData (153 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 153 16 3784 (56,32) 1
  · change directData.mixedMaps[153]!.pairNumbers[16]! = 3784
    rw [mixed_numbers_code153]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (56,32) 1 3 8 10 153
      masks056 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[153]!.signs[16]! = 1
    rw [mixed_signs_code153]
    decide
  · exact Or.inl rfl

theorem mixed_row_code153_index017 :
    MixedNaturalRow directData (153 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 153 17 3283 (49,0) 1
  · change directData.mixedMaps[153]!.pairNumbers[17]! = 3283
    rw [mixed_numbers_code153]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (49,0) 9 9 0 0 153
      masks049 masks000 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[153]!.signs[17]! = 1
    rw [mixed_signs_code153]
    decide
  · exact Or.inl rfl

theorem mixed_row_code153_index018 :
    MixedNaturalRow directData (153 : Fin 256) 18 := by
  apply mixed_natural_row_of_queries directData 153 18 3219 (48,3) (-1)
  · change directData.mixedMaps[153]!.pairNumbers[18]! = 3219
    rw [mixed_numbers_code153]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (48,3) 9 1 0 8 153
      masks048 masks003 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[153]!.signs[18]! = (-1)
    rw [mixed_signs_code153]
    decide
  · exact Or.inr rfl

theorem mixed_row_code153_index019 :
    MixedNaturalRow directData (153 : Fin 256) 19 := by
  apply mixed_natural_row_of_queries directData 153 19 3351 (50,1) (-1)
  · change directData.mixedMaps[153]!.pairNumbers[19]! = 3351
    rw [mixed_numbers_code153]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (50,1) 1 9 8 0 153
      masks050 masks001 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[153]!.signs[19]! = (-1)
    rw [mixed_signs_code153]
    decide
  · exact Or.inr rfl

theorem mixed_row_code153_index020 :
    MixedNaturalRow directData (153 : Fin 256) 20 := by
  apply mixed_natural_row_of_queries directData 153 20 2538 (37,59) (-1)
  · change directData.mixedMaps[153]!.pairNumbers[20]! = 2538
    rw [mixed_numbers_code153]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (37,59) 1 0 8 9 153
      masks037 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[153]!.signs[20]! = (-1)
    rw [mixed_signs_code153]
    decide
  · exact Or.inr rfl

theorem mixed_row_code153_index021 :
    MixedNaturalRow directData (153 : Fin 256) 21 := by
  apply mixed_natural_row_of_queries directData 153 21 2670 (39,57) (-1)
  · change directData.mixedMaps[153]!.pairNumbers[21]! = 2670
    rw [mixed_numbers_code153]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (39,57) 9 8 0 1 153
      masks039 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[153]!.signs[21]! = (-1)
    rw [mixed_signs_code153]
    decide
  · exact Or.inr rfl

theorem mixed_row_code153_index022 :
    MixedNaturalRow directData (153 : Fin 256) 22 := by
  apply mixed_natural_row_of_queries directData 153 22 2606 (38,60) 1
  · change directData.mixedMaps[153]!.pairNumbers[22]! = 2606
    rw [mixed_numbers_code153]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (38,60) 9 0 0 9 153
      masks038 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[153]!.signs[22]! = 1
    rw [mixed_signs_code153]
    decide
  · exact Or.inl rfl

theorem mixed_row_code153_index023 :
    MixedNaturalRow directData (153 : Fin 256) 23 := by
  apply mixed_natural_row_of_queries directData 153 23 2738 (40,58) 1
  · change directData.mixedMaps[153]!.pairNumbers[23]! = 2738
    rw [mixed_numbers_code153]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (40,58) 1 8 8 1 153
      masks040 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[153]!.signs[23]! = 1
    rw [mixed_signs_code153]
    decide
  · exact Or.inl rfl

theorem mixed_row_code153_index024 :
    MixedNaturalRow directData (153 : Fin 256) 24 := by
  apply mixed_natural_row_of_queries directData 153 24 3858 (57,39) (-1)
  · change directData.mixedMaps[153]!.pairNumbers[24]! = 3858
    rw [mixed_numbers_code153]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (57,39) 0 1 9 8 153
      masks057 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[153]!.signs[24]! = (-1)
    rw [mixed_signs_code153]
    decide
  · exact Or.inr rfl

theorem mixed_row_code153_index025 :
    MixedNaturalRow directData (153 : Fin 256) 25 := by
  apply mixed_natural_row_of_queries directData 153 25 3990 (59,37) (-1)
  · change directData.mixedMaps[153]!.pairNumbers[25]! = 3990
    rw [mixed_numbers_code153]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (59,37) 8 9 1 0 153
      masks059 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[153]!.signs[25]! = (-1)
    rw [mixed_signs_code153]
    decide
  · exact Or.inr rfl

theorem mixed_row_code153_index026 :
    MixedNaturalRow directData (153 : Fin 256) 26 := by
  apply mixed_natural_row_of_queries directData 153 26 3926 (58,40) 1
  · change directData.mixedMaps[153]!.pairNumbers[26]! = 3926
    rw [mixed_numbers_code153]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (58,40) 8 1 1 8 153
      masks058 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[153]!.signs[26]! = 1
    rw [mixed_signs_code153]
    decide
  · exact Or.inl rfl

theorem mixed_row_code153_index027 :
    MixedNaturalRow directData (153 : Fin 256) 27 := by
  apply mixed_natural_row_of_queries directData 153 27 4058 (60,38) 1
  · change directData.mixedMaps[153]!.pairNumbers[27]! = 4058
    rw [mixed_numbers_code153]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (60,38) 0 9 9 0 153
      masks060 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[153]!.signs[27]! = 1
    rw [mixed_signs_code153]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code153 :
    ∀ i : Fin ((mixedCoordinates directData).gram 153).dimension,
      MixedRowSound directData (153 : Fin 256) i := by
  apply mixed_rows_of_natural directData 153 28 mixed_dimension_code153
  intro j
  fin_cases j
  · exact mixed_row_code153_index000
  · exact mixed_row_code153_index001
  · exact mixed_row_code153_index002
  · exact mixed_row_code153_index003
  · exact mixed_row_code153_index004
  · exact mixed_row_code153_index005
  · exact mixed_row_code153_index006
  · exact mixed_row_code153_index007
  · exact mixed_row_code153_index008
  · exact mixed_row_code153_index009
  · exact mixed_row_code153_index010
  · exact mixed_row_code153_index011
  · exact mixed_row_code153_index012
  · exact mixed_row_code153_index013
  · exact mixed_row_code153_index014
  · exact mixed_row_code153_index015
  · exact mixed_row_code153_index016
  · exact mixed_row_code153_index017
  · exact mixed_row_code153_index018
  · exact mixed_row_code153_index019
  · exact mixed_row_code153_index020
  · exact mixed_row_code153_index021
  · exact mixed_row_code153_index022
  · exact mixed_row_code153_index023
  · exact mixed_row_code153_index024
  · exact mixed_row_code153_index025
  · exact mixed_row_code153_index026
  · exact mixed_row_code153_index027

end PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data
