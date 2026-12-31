/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/RowsPart04
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/RowsPart04.holo_row_code148_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes144Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code148_index000 :
    HoloNaturalRow directData (148 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 148 0 256 (sortPair 3 61) 1
  · change directData.holoMaps[148]!.pairNumbers[0]! = 256
    rw [holo_numbers_code148]
    decide
  · exact row_decode_of_list_query directData 256 (sortPair 3 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 61) 0 8 4 1 148
      masks003 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[148]!.signs[0]! = 1
    rw [holo_signs_code148]
    decide
  · exact Or.inl rfl

theorem holo_row_code148_index001 :
    HoloNaturalRow directData (148 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 148 1 318 (sortPair 4 60) 1
  · change directData.holoMaps[148]!.pairNumbers[1]! = 318
    rw [holo_numbers_code148]
    decide
  · exact row_decode_of_list_query directData 318 (sortPair 4 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 60) 4 0 0 9 148
      masks004 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[148]!.signs[1]! = 1
    rw [holo_signs_code148]
    decide
  · exact Or.inl rfl

theorem holo_row_code148_index002 :
    HoloNaturalRow directData (148 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 148 2 498 (sortPair 7 57) 1
  · change directData.holoMaps[148]!.pairNumbers[2]! = 498
    rw [holo_numbers_code148]
    decide
  · exact row_decode_of_list_query directData 498 (sortPair 7 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 57) 4 8 0 1 148
      masks007 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[148]!.signs[2]! = 1
    rw [holo_signs_code148]
    decide
  · exact Or.inl rfl

theorem holo_row_code148_index003 :
    HoloNaturalRow directData (148 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 148 3 439 (sortPair 6 58) (-1)
  · change directData.holoMaps[148]!.pairNumbers[3]! = 439
    rw [holo_numbers_code148]
    decide
  · exact row_decode_of_list_query directData 439 (sortPair 6 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 58) 12 8 8 1 148
      masks006 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[148]!.signs[3]! = (-1)
    rw [holo_signs_code148]
    decide
  · exact Or.inr rfl

theorem holo_row_code148_index004 :
    HoloNaturalRow directData (148 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 148 4 379 (sortPair 5 59) (-1)
  · change directData.holoMaps[148]!.pairNumbers[4]! = 379
    rw [holo_numbers_code148]
    decide
  · exact row_decode_of_list_query directData 379 (sortPair 5 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 59) 12 0 8 9 148
      masks005 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[148]!.signs[4]! = (-1)
    rw [holo_signs_code148]
    decide
  · exact Or.inr rfl

theorem holo_row_code148_index005 :
    HoloNaturalRow directData (148 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 148 5 734 (sortPair 11 63) 1
  · change directData.holoMaps[148]!.pairNumbers[5]! = 734
    rw [holo_numbers_code148]
    decide
  · exact row_decode_of_list_query directData 734 (sortPair 11 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 63) 4 12 0 5 148
      masks011 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[148]!.signs[5]! = 1
    rw [holo_signs_code148]
    decide
  · exact Or.inl rfl

theorem holo_row_code148_index006 :
    HoloNaturalRow directData (148 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 148 6 947 (sortPair 15 62) 1
  · change directData.holoMaps[148]!.pairNumbers[6]! = 947
    rw [holo_numbers_code148]
    decide
  · exact row_decode_of_list_query directData 947 (sortPair 15 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 62) 0 12 4 5 148
      masks015 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[148]!.signs[6]! = 1
    rw [holo_signs_code148]
    decide
  · exact Or.inl rfl

theorem holo_row_code148_index007 :
    HoloNaturalRow directData (148 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 148 7 1936 (sortPair 41 50) (-1)
  · change directData.holoMaps[148]!.pairNumbers[7]! = 1936
    rw [holo_numbers_code148]
    decide
  · exact row_decode_of_list_query directData 1936 (sortPair 41 50) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 41 50) 5 0 1 9 148
      masks041 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[148]!.signs[7]! = (-1)
    rw [holo_signs_code148]
    decide
  · exact Or.inr rfl

theorem holo_row_code148_index008 :
    HoloNaturalRow directData (148 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 148 8 1911 (sortPair 40 51) (-1)
  · change directData.holoMaps[148]!.pairNumbers[8]! = 1911
    rw [holo_numbers_code148]
    decide
  · exact row_decode_of_list_query directData 1911 (sortPair 40 51) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 40 51) 1 8 5 1 148
      masks040 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[148]!.signs[8]! = (-1)
    rw [holo_signs_code148]
    decide
  · exact Or.inr rfl

theorem holo_rows_code148 :
    ∀ i : Fin ((holoCoordinates directData).gram 148).dimension,
      HoloRowSound directData (148 : Fin 256) i := by
  apply holo_rows_of_natural directData 148 9 holo_dimension_code148
  intro j
  fin_cases j
  · exact holo_row_code148_index000
  · exact holo_row_code148_index001
  · exact holo_row_code148_index002
  · exact holo_row_code148_index003
  · exact holo_row_code148_index004
  · exact holo_row_code148_index005
  · exact holo_row_code148_index006
  · exact holo_row_code148_index007
  · exact holo_row_code148_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code148_index000 :
    MixedNaturalRow directData (148 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 148 0 262 (3,61) 1
  · change directData.mixedMaps[148]!.pairNumbers[0]! = 262
    rw [mixed_numbers_code148]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (3,61) 0 8 4 1 148
      masks003 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[148]!.signs[0]! = 1
    rw [mixed_signs_code148]
    decide
  · exact Or.inl rfl

theorem mixed_row_code148_index001 :
    MixedNaturalRow directData (148 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 148 1 328 (4,60) 1
  · change directData.mixedMaps[148]!.pairNumbers[1]! = 328
    rw [mixed_numbers_code148]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (4,60) 4 0 0 9 148
      masks004 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[148]!.signs[1]! = 1
    rw [mixed_signs_code148]
    decide
  · exact Or.inl rfl

theorem mixed_row_code148_index002 :
    MixedNaturalRow directData (148 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 148 2 526 (7,57) 1
  · change directData.mixedMaps[148]!.pairNumbers[2]! = 526
    rw [mixed_numbers_code148]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (7,57) 4 8 0 1 148
      masks007 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[148]!.signs[2]! = 1
    rw [mixed_signs_code148]
    decide
  · exact Or.inl rfl

theorem mixed_row_code148_index003 :
    MixedNaturalRow directData (148 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 148 3 460 (6,58) (-1)
  · change directData.mixedMaps[148]!.pairNumbers[3]! = 460
    rw [mixed_numbers_code148]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (6,58) 12 8 8 1 148
      masks006 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[148]!.signs[3]! = (-1)
    rw [mixed_signs_code148]
    decide
  · exact Or.inr rfl

theorem mixed_row_code148_index004 :
    MixedNaturalRow directData (148 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 148 4 394 (5,59) (-1)
  · change directData.mixedMaps[148]!.pairNumbers[4]! = 394
    rw [mixed_numbers_code148]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (5,59) 12 0 8 9 148
      masks005 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[148]!.signs[4]! = (-1)
    rw [mixed_signs_code148]
    decide
  · exact Or.inr rfl

theorem mixed_row_code148_index005 :
    MixedNaturalRow directData (148 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 148 5 800 (11,63) 1
  · change directData.mixedMaps[148]!.pairNumbers[5]! = 800
    rw [mixed_numbers_code148]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (11,63) 4 12 0 5 148
      masks011 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[148]!.signs[5]! = 1
    rw [mixed_signs_code148]
    decide
  · exact Or.inl rfl

theorem mixed_row_code148_index006 :
    MixedNaturalRow directData (148 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 148 6 1067 (15,62) 1
  · change directData.mixedMaps[148]!.pairNumbers[6]! = 1067
    rw [mixed_numbers_code148]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (15,62) 0 12 4 5 148
      masks015 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[148]!.signs[6]! = 1
    rw [mixed_signs_code148]
    decide
  · exact Or.inl rfl

theorem mixed_row_code148_index007 :
    MixedNaturalRow directData (148 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 148 7 3826 (57,7) 1
  · change directData.mixedMaps[148]!.pairNumbers[7]! = 3826
    rw [mixed_numbers_code148]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (57,7) 0 1 4 8 148
      masks057 masks007 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[148]!.signs[7]! = 1
    rw [mixed_signs_code148]
    decide
  · exact Or.inl rfl

theorem mixed_row_code148_index008 :
    MixedNaturalRow directData (148 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 148 8 4024 (60,4) 1
  · change directData.mixedMaps[148]!.pairNumbers[8]! = 4024
    rw [mixed_numbers_code148]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (60,4) 0 9 4 0 148
      masks060 masks004 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[148]!.signs[8]! = 1
    rw [mixed_signs_code148]
    decide
  · exact Or.inl rfl

theorem mixed_row_code148_index009 :
    MixedNaturalRow directData (148 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 148 9 3958 (59,5) (-1)
  · change directData.mixedMaps[148]!.pairNumbers[9]! = 3958
    rw [mixed_numbers_code148]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (59,5) 8 9 12 0 148
      masks059 masks005 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[148]!.signs[9]! = (-1)
    rw [mixed_signs_code148]
    decide
  · exact Or.inr rfl

theorem mixed_row_code148_index010 :
    MixedNaturalRow directData (148 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 148 10 3892 (58,6) (-1)
  · change directData.mixedMaps[148]!.pairNumbers[10]! = 3892
    rw [mixed_numbers_code148]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (58,6) 8 1 12 8 148
      masks058 masks006 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[148]!.signs[10]! = (-1)
    rw [mixed_signs_code148]
    decide
  · exact Or.inr rfl

theorem mixed_row_code148_index011 :
    MixedNaturalRow directData (148 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 148 11 4090 (61,3) 1
  · change directData.mixedMaps[148]!.pairNumbers[11]! = 4090
    rw [mixed_numbers_code148]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (61,3) 4 1 0 8 148
      masks061 masks003 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[148]!.signs[11]! = 1
    rw [mixed_signs_code148]
    decide
  · exact Or.inl rfl

theorem mixed_row_code148_index012 :
    MixedNaturalRow directData (148 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 148 12 4169 (62,15) 1
  · change directData.mixedMaps[148]!.pairNumbers[12]! = 4169
    rw [mixed_numbers_code148]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (62,15) 4 5 0 12 148
      masks062 masks015 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[148]!.signs[12]! = 1
    rw [mixed_signs_code148]
    decide
  · exact Or.inl rfl

theorem mixed_row_code148_index013 :
    MixedNaturalRow directData (148 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 148 13 4232 (63,11) 1
  · change directData.mixedMaps[148]!.pairNumbers[13]! = 4232
    rw [mixed_numbers_code148]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (63,11) 0 5 4 12 148
      masks063 masks011 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[148]!.signs[13]! = 1
    rw [mixed_signs_code148]
    decide
  · exact Or.inl rfl

theorem mixed_row_code148_index014 :
    MixedNaturalRow directData (148 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 148 14 3391 (50,41) (-1)
  · change directData.mixedMaps[148]!.pairNumbers[14]! = 3391
    rw [mixed_numbers_code148]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (50,41) 1 9 5 0 148
      masks050 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[148]!.signs[14]! = (-1)
    rw [mixed_signs_code148]
    decide
  · exact Or.inr rfl

theorem mixed_row_code148_index015 :
    MixedNaturalRow directData (148 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 148 15 3457 (51,40) (-1)
  · change directData.mixedMaps[148]!.pairNumbers[15]! = 3457
    rw [mixed_numbers_code148]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (51,40) 5 1 1 8 148
      masks051 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[148]!.signs[15]! = (-1)
    rw [mixed_signs_code148]
    decide
  · exact Or.inr rfl

theorem mixed_row_code148_index016 :
    MixedNaturalRow directData (148 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 148 16 2731 (40,51) (-1)
  · change directData.mixedMaps[148]!.pairNumbers[16]! = 2731
    rw [mixed_numbers_code148]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (40,51) 1 8 5 1 148
      masks040 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[148]!.signs[16]! = (-1)
    rw [mixed_signs_code148]
    decide
  · exact Or.inr rfl

theorem mixed_row_code148_index017 :
    MixedNaturalRow directData (148 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 148 17 2797 (41,50) (-1)
  · change directData.mixedMaps[148]!.pairNumbers[17]! = 2797
    rw [mixed_numbers_code148]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (41,50) 5 0 1 9 148
      masks041 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[148]!.signs[17]! = (-1)
    rw [mixed_signs_code148]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code148 :
    ∀ i : Fin ((mixedCoordinates directData).gram 148).dimension,
      MixedRowSound directData (148 : Fin 256) i := by
  apply mixed_rows_of_natural directData 148 18 mixed_dimension_code148
  intro j
  fin_cases j
  · exact mixed_row_code148_index000
  · exact mixed_row_code148_index001
  · exact mixed_row_code148_index002
  · exact mixed_row_code148_index003
  · exact mixed_row_code148_index004
  · exact mixed_row_code148_index005
  · exact mixed_row_code148_index006
  · exact mixed_row_code148_index007
  · exact mixed_row_code148_index008
  · exact mixed_row_code148_index009
  · exact mixed_row_code148_index010
  · exact mixed_row_code148_index011
  · exact mixed_row_code148_index012
  · exact mixed_row_code148_index013
  · exact mixed_row_code148_index014
  · exact mixed_row_code148_index015
  · exact mixed_row_code148_index016
  · exact mixed_row_code148_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data
