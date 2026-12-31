/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/RowsPart12
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/RowsPart12.holo_row_code156_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes144Data.FactsPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code156_index000 :
    HoloNaturalRow directData (156 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 156 0 192 (sortPair 2 61) 1
  · change directData.holoMaps[156]!.pairNumbers[0]! = 192
    rw [holo_numbers_code156]
    decide
  · exact row_decode_of_list_query directData 192 (sortPair 2 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 61) 8 8 4 1 156
      masks002 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[156]!.signs[0]! = 1
    rw [holo_signs_code156]
    decide
  · exact Or.inl rfl

theorem holo_row_code156_index001 :
    HoloNaturalRow directData (156 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 156 1 317 (sortPair 4 59) 1
  · change directData.holoMaps[156]!.pairNumbers[1]! = 317
    rw [holo_numbers_code156]
    decide
  · exact row_decode_of_list_query directData 317 (sortPair 4 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 59) 4 0 8 9 156
      masks004 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[156]!.signs[1]! = 1
    rw [holo_signs_code156]
    decide
  · exact Or.inl rfl

theorem holo_row_code156_index002 :
    HoloNaturalRow directData (156 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 156 2 438 (sortPair 6 57) 1
  · change directData.holoMaps[156]!.pairNumbers[2]! = 438
    rw [holo_numbers_code156]
    decide
  · exact row_decode_of_list_query directData 438 (sortPair 6 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 57) 12 8 0 1 156
      masks006 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[156]!.signs[2]! = 1
    rw [holo_signs_code156]
    decide
  · exact Or.inl rfl

theorem holo_row_code156_index003 :
    HoloNaturalRow directData (156 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 156 3 380 (sortPair 5 60) (-1)
  · change directData.holoMaps[156]!.pairNumbers[3]! = 380
    rw [holo_numbers_code156]
    decide
  · exact row_decode_of_list_query directData 380 (sortPair 5 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 60) 12 0 0 9 156
      masks005 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[156]!.signs[3]! = (-1)
    rw [holo_signs_code156]
    decide
  · exact Or.inr rfl

theorem holo_row_code156_index004 :
    HoloNaturalRow directData (156 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 156 4 499 (sortPair 7 58) (-1)
  · change directData.holoMaps[156]!.pairNumbers[4]! = 499
    rw [holo_numbers_code156]
    decide
  · exact row_decode_of_list_query directData 499 (sortPair 7 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 58) 4 8 8 1 156
      masks007 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[156]!.signs[4]! = (-1)
    rw [holo_signs_code156]
    decide
  · exact Or.inr rfl

theorem holo_row_code156_index005 :
    HoloNaturalRow directData (156 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 156 5 678 (sortPair 10 63) 1
  · change directData.holoMaps[156]!.pairNumbers[5]! = 678
    rw [holo_numbers_code156]
    decide
  · exact row_decode_of_list_query directData 678 (sortPair 10 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 63) 12 12 0 5 156
      masks010 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[156]!.signs[5]! = 1
    rw [holo_signs_code156]
    decide
  · exact Or.inl rfl

theorem holo_row_code156_index006 :
    HoloNaturalRow directData (156 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 156 6 895 (sortPair 14 62) 1
  · change directData.holoMaps[156]!.pairNumbers[6]! = 895
    rw [holo_numbers_code156]
    decide
  · exact row_decode_of_list_query directData 895 (sortPair 14 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 62) 8 12 4 5 156
      masks014 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[156]!.signs[6]! = 1
    rw [holo_signs_code156]
    decide
  · exact Or.inl rfl

theorem holo_row_code156_index007 :
    HoloNaturalRow directData (156 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 156 7 1935 (sortPair 41 49) (-1)
  · change directData.holoMaps[156]!.pairNumbers[7]! = 1935
    rw [holo_numbers_code156]
    decide
  · exact row_decode_of_list_query directData 1935 (sortPair 41 49) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 41 49) 5 0 9 9 156
      masks041 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[156]!.signs[7]! = (-1)
    rw [holo_signs_code156]
    decide
  · exact Or.inr rfl

theorem holo_row_code156_index008 :
    HoloNaturalRow directData (156 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 156 8 1884 (sortPair 39 51) (-1)
  · change directData.holoMaps[156]!.pairNumbers[8]! = 1884
    rw [holo_numbers_code156]
    decide
  · exact row_decode_of_list_query directData 1884 (sortPair 39 51) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 39 51) 9 8 5 1 156
      masks039 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[156]!.signs[8]! = (-1)
    rw [holo_signs_code156]
    decide
  · exact Or.inr rfl

theorem holo_rows_code156 :
    ∀ i : Fin ((holoCoordinates directData).gram 156).dimension,
      HoloRowSound directData (156 : Fin 256) i := by
  apply holo_rows_of_natural directData 156 9 holo_dimension_code156
  intro j
  fin_cases j
  · exact holo_row_code156_index000
  · exact holo_row_code156_index001
  · exact holo_row_code156_index002
  · exact holo_row_code156_index003
  · exact holo_row_code156_index004
  · exact holo_row_code156_index005
  · exact holo_row_code156_index006
  · exact holo_row_code156_index007
  · exact holo_row_code156_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code156_index000 :
    MixedNaturalRow directData (156 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 156 0 195 (2,61) 1
  · change directData.mixedMaps[156]!.pairNumbers[0]! = 195
    rw [mixed_numbers_code156]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (2,61) 8 8 4 1 156
      masks002 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[156]!.signs[0]! = 1
    rw [mixed_signs_code156]
    decide
  · exact Or.inl rfl

theorem mixed_row_code156_index001 :
    MixedNaturalRow directData (156 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 156 1 327 (4,59) 1
  · change directData.mixedMaps[156]!.pairNumbers[1]! = 327
    rw [mixed_numbers_code156]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (4,59) 4 0 8 9 156
      masks004 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[156]!.signs[1]! = 1
    rw [mixed_signs_code156]
    decide
  · exact Or.inl rfl

theorem mixed_row_code156_index002 :
    MixedNaturalRow directData (156 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 156 2 459 (6,57) 1
  · change directData.mixedMaps[156]!.pairNumbers[2]! = 459
    rw [mixed_numbers_code156]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (6,57) 12 8 0 1 156
      masks006 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[156]!.signs[2]! = 1
    rw [mixed_signs_code156]
    decide
  · exact Or.inl rfl

theorem mixed_row_code156_index003 :
    MixedNaturalRow directData (156 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 156 3 395 (5,60) (-1)
  · change directData.mixedMaps[156]!.pairNumbers[3]! = 395
    rw [mixed_numbers_code156]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (5,60) 12 0 0 9 156
      masks005 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[156]!.signs[3]! = (-1)
    rw [mixed_signs_code156]
    decide
  · exact Or.inr rfl

theorem mixed_row_code156_index004 :
    MixedNaturalRow directData (156 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 156 4 527 (7,58) (-1)
  · change directData.mixedMaps[156]!.pairNumbers[4]! = 527
    rw [mixed_numbers_code156]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (7,58) 4 8 8 1 156
      masks007 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[156]!.signs[4]! = (-1)
    rw [mixed_signs_code156]
    decide
  · exact Or.inr rfl

theorem mixed_row_code156_index005 :
    MixedNaturalRow directData (156 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 156 5 733 (10,63) 1
  · change directData.mixedMaps[156]!.pairNumbers[5]! = 733
    rw [mixed_numbers_code156]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (10,63) 12 12 0 5 156
      masks010 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[156]!.signs[5]! = 1
    rw [mixed_signs_code156]
    decide
  · exact Or.inl rfl

theorem mixed_row_code156_index006 :
    MixedNaturalRow directData (156 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 156 6 1000 (14,62) 1
  · change directData.mixedMaps[156]!.pairNumbers[6]! = 1000
    rw [mixed_numbers_code156]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (14,62) 8 12 4 5 156
      masks014 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[156]!.signs[6]! = 1
    rw [mixed_signs_code156]
    decide
  · exact Or.inl rfl

theorem mixed_row_code156_index007 :
    MixedNaturalRow directData (156 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 156 7 3825 (57,6) 1
  · change directData.mixedMaps[156]!.pairNumbers[7]! = 3825
    rw [mixed_numbers_code156]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (57,6) 0 1 12 8 156
      masks057 masks006 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[156]!.signs[7]! = 1
    rw [mixed_signs_code156]
    decide
  · exact Or.inl rfl

theorem mixed_row_code156_index008 :
    MixedNaturalRow directData (156 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 156 8 3957 (59,4) 1
  · change directData.mixedMaps[156]!.pairNumbers[8]! = 3957
    rw [mixed_numbers_code156]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (59,4) 8 9 4 0 156
      masks059 masks004 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[156]!.signs[8]! = 1
    rw [mixed_signs_code156]
    decide
  · exact Or.inl rfl

theorem mixed_row_code156_index009 :
    MixedNaturalRow directData (156 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 156 9 3893 (58,7) (-1)
  · change directData.mixedMaps[156]!.pairNumbers[9]! = 3893
    rw [mixed_numbers_code156]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (58,7) 8 1 4 8 156
      masks058 masks007 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[156]!.signs[9]! = (-1)
    rw [mixed_signs_code156]
    decide
  · exact Or.inr rfl

theorem mixed_row_code156_index010 :
    MixedNaturalRow directData (156 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 156 10 4025 (60,5) (-1)
  · change directData.mixedMaps[156]!.pairNumbers[10]! = 4025
    rw [mixed_numbers_code156]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (60,5) 0 9 12 0 156
      masks060 masks005 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[156]!.signs[10]! = (-1)
    rw [mixed_signs_code156]
    decide
  · exact Or.inr rfl

theorem mixed_row_code156_index011 :
    MixedNaturalRow directData (156 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 156 11 4089 (61,2) 1
  · change directData.mixedMaps[156]!.pairNumbers[11]! = 4089
    rw [mixed_numbers_code156]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (61,2) 4 1 8 8 156
      masks061 masks002 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[156]!.signs[11]! = 1
    rw [mixed_signs_code156]
    decide
  · exact Or.inl rfl

theorem mixed_row_code156_index012 :
    MixedNaturalRow directData (156 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 156 12 4168 (62,14) 1
  · change directData.mixedMaps[156]!.pairNumbers[12]! = 4168
    rw [mixed_numbers_code156]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (62,14) 4 5 8 12 156
      masks062 masks014 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[156]!.signs[12]! = 1
    rw [mixed_signs_code156]
    decide
  · exact Or.inl rfl

theorem mixed_row_code156_index013 :
    MixedNaturalRow directData (156 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 156 13 4231 (63,10) 1
  · change directData.mixedMaps[156]!.pairNumbers[13]! = 4231
    rw [mixed_numbers_code156]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (63,10) 0 5 12 12 156
      masks063 masks010 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[156]!.signs[13]! = 1
    rw [mixed_signs_code156]
    decide
  · exact Or.inl rfl

theorem mixed_row_code156_index014 :
    MixedNaturalRow directData (156 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 156 14 3324 (49,41) (-1)
  · change directData.mixedMaps[156]!.pairNumbers[14]! = 3324
    rw [mixed_numbers_code156]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (49,41) 9 9 5 0 156
      masks049 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[156]!.signs[14]! = (-1)
    rw [mixed_signs_code156]
    decide
  · exact Or.inr rfl

theorem mixed_row_code156_index015 :
    MixedNaturalRow directData (156 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 156 15 3456 (51,39) (-1)
  · change directData.mixedMaps[156]!.pairNumbers[15]! = 3456
    rw [mixed_numbers_code156]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (51,39) 5 1 9 8 156
      masks051 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[156]!.signs[15]! = (-1)
    rw [mixed_signs_code156]
    decide
  · exact Or.inr rfl

theorem mixed_row_code156_index016 :
    MixedNaturalRow directData (156 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 156 16 2664 (39,51) (-1)
  · change directData.mixedMaps[156]!.pairNumbers[16]! = 2664
    rw [mixed_numbers_code156]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (39,51) 9 8 5 1 156
      masks039 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[156]!.signs[16]! = (-1)
    rw [mixed_signs_code156]
    decide
  · exact Or.inr rfl

theorem mixed_row_code156_index017 :
    MixedNaturalRow directData (156 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 156 17 2796 (41,49) (-1)
  · change directData.mixedMaps[156]!.pairNumbers[17]! = 2796
    rw [mixed_numbers_code156]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (41,49) 5 0 9 9 156
      masks041 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[156]!.signs[17]! = (-1)
    rw [mixed_signs_code156]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code156 :
    ∀ i : Fin ((mixedCoordinates directData).gram 156).dimension,
      MixedRowSound directData (156 : Fin 256) i := by
  apply mixed_rows_of_natural directData 156 18 mixed_dimension_code156
  intro j
  fin_cases j
  · exact mixed_row_code156_index000
  · exact mixed_row_code156_index001
  · exact mixed_row_code156_index002
  · exact mixed_row_code156_index003
  · exact mixed_row_code156_index004
  · exact mixed_row_code156_index005
  · exact mixed_row_code156_index006
  · exact mixed_row_code156_index007
  · exact mixed_row_code156_index008
  · exact mixed_row_code156_index009
  · exact mixed_row_code156_index010
  · exact mixed_row_code156_index011
  · exact mixed_row_code156_index012
  · exact mixed_row_code156_index013
  · exact mixed_row_code156_index014
  · exact mixed_row_code156_index015
  · exact mixed_row_code156_index016
  · exact mixed_row_code156_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data
