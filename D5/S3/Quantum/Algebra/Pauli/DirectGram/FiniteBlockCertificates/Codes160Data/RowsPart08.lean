/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/RowsPart08
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/RowsPart08.holo_row_code168_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes160Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code168_index000 :
    HoloNaturalRow directData (168 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 168 0 32 (sortPair 0 32) 1
  · change directData.holoMaps[168]!.pairNumbers[0]! = 32
    rw [holo_numbers_code168]
    decide
  · exact row_decode_of_list_query directData 32 (sortPair 0 32) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 32) 0 0 8 10 168
      masks000 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[168]!.signs[0]! = 1
    rw [holo_signs_code168]
    decide
  · exact Or.inl rfl

theorem holo_row_code168_index001 :
    HoloNaturalRow directData (168 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 168 1 161 (sortPair 2 30) 1
  · change directData.holoMaps[168]!.pairNumbers[1]! = 161
    rw [holo_numbers_code168]
    decide
  · exact row_decode_of_list_query directData 161 (sortPair 2 30) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 30) 8 8 0 2 168
      masks002 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[168]!.signs[1]! = 1
    rw [holo_signs_code168]
    decide
  · exact Or.inl rfl

theorem holo_row_code168_index002 :
    HoloNaturalRow directData (168 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 168 2 415 (sortPair 6 34) 1
  · change directData.holoMaps[168]!.pairNumbers[2]! = 415
    rw [holo_numbers_code168]
    decide
  · exact row_decode_of_list_query directData 415 (sortPair 6 34) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 34) 12 8 4 2 168
      masks006 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[168]!.signs[2]! = 1
    rw [holo_signs_code168]
    decide
  · exact Or.inl rfl

theorem holo_row_code168_index003 :
    HoloNaturalRow directData (168 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 168 3 650 (sortPair 10 35) 1
  · change directData.holoMaps[168]!.pairNumbers[3]! = 650
    rw [holo_numbers_code168]
    decide
  · exact row_decode_of_list_query directData 650 (sortPair 10 35) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 35) 12 12 4 6 168
      masks010 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[168]!.signs[3]! = 1
    rw [holo_signs_code168]
    decide
  · exact Or.inl rfl

theorem holo_row_code168_index004 :
    HoloNaturalRow directData (168 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 168 4 869 (sortPair 14 36) 1
  · change directData.holoMaps[168]!.pairNumbers[4]! = 869
    rw [holo_numbers_code168]
    decide
  · exact row_decode_of_list_query directData 869 (sortPair 14 36) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 36) 8 12 0 6 168
      masks014 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[168]!.signs[4]! = 1
    rw [holo_signs_code168]
    decide
  · exact Or.inl rfl

theorem holo_row_code168_index005 :
    HoloNaturalRow directData (168 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 168 5 1879 (sortPair 39 46) 1
  · change directData.holoMaps[168]!.pairNumbers[5]! = 1879
    rw [holo_numbers_code168]
    decide
  · exact row_decode_of_list_query directData 1879 (sortPair 39 46) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 39 46) 9 8 1 2 168
      masks039 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[168]!.signs[5]! = 1
    rw [holo_signs_code168]
    decide
  · exact Or.inl rfl

theorem holo_row_code168_index006 :
    HoloNaturalRow directData (168 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 168 6 2114 (sortPair 49 56) 1
  · change directData.holoMaps[168]!.pairNumbers[6]! = 2114
    rw [holo_numbers_code168]
    decide
  · exact row_decode_of_list_query directData 2114 (sortPair 49 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 49 56) 9 9 1 3 168
      masks049 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[168]!.signs[6]! = 1
    rw [holo_signs_code168]
    decide
  · exact Or.inl rfl

theorem holo_row_code168_index007 :
    HoloNaturalRow directData (168 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 168 7 2249 (sortPair 59 66) 1
  · change directData.holoMaps[168]!.pairNumbers[7]! = 2249
    rw [holo_numbers_code168]
    decide
  · exact row_decode_of_list_query directData 2249 (sortPair 59 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 59 66) 8 9 0 3 168
      masks059 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[168]!.signs[7]! = 1
    rw [holo_signs_code168]
    decide
  · exact Or.inl rfl

theorem holo_row_code168_index008 :
    HoloNaturalRow directData (168 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 168 8 99 (sortPair 1 33) (-1)
  · change directData.holoMaps[168]!.pairNumbers[8]! = 99
    rw [holo_numbers_code168]
    decide
  · exact row_decode_of_list_query directData 99 (sortPair 1 33) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 33) 8 0 0 10 168
      masks001 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[168]!.signs[8]! = (-1)
    rw [holo_signs_code168]
    decide
  · exact Or.inr rfl

theorem holo_row_code168_index009 :
    HoloNaturalRow directData (168 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 168 9 226 (sortPair 3 31) (-1)
  · change directData.holoMaps[168]!.pairNumbers[9]! = 226
    rw [holo_numbers_code168]
    decide
  · exact row_decode_of_list_query directData 226 (sortPair 3 31) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 31) 0 8 8 2 168
      masks003 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[168]!.signs[9]! = (-1)
    rw [holo_signs_code168]
    decide
  · exact Or.inr rfl

theorem holo_row_code168_index010 :
    HoloNaturalRow directData (168 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 168 10 1058 (sortPair 18 23) (-1)
  · change directData.holoMaps[168]!.pairNumbers[10]! = 1058
    rw [holo_numbers_code168]
    decide
  · exact row_decode_of_list_query directData 1058 (sortPair 18 23) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 18 23) 10 8 2 2 168
      masks018 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[168]!.signs[10]! = (-1)
    rw [holo_signs_code168]
    decide
  · exact Or.inr rfl

theorem holo_row_code168_index011 :
    HoloNaturalRow directData (168 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 168 11 961 (sortPair 16 25) (-1)
  · change directData.holoMaps[168]!.pairNumbers[11]! = 961
    rw [holo_numbers_code168]
    decide
  · exact row_decode_of_list_query directData 961 (sortPair 16 25) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 16 25) 2 0 10 10 168
      masks016 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[168]!.signs[11]! = (-1)
    rw [holo_signs_code168]
    decide
  · exact Or.inr rfl

theorem holo_row_code168_index012 :
    HoloNaturalRow directData (168 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 168 12 1107 (sortPair 19 24) 1
  · change directData.holoMaps[168]!.pairNumbers[12]! = 1107
    rw [holo_numbers_code168]
    decide
  · exact row_decode_of_list_query directData 1107 (sortPair 19 24) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 19 24) 2 8 10 2 168
      masks019 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[168]!.signs[12]! = 1
    rw [holo_signs_code168]
    decide
  · exact Or.inl rfl

theorem holo_row_code168_index013 :
    HoloNaturalRow directData (168 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 168 13 1012 (sortPair 17 26) 1
  · change directData.holoMaps[168]!.pairNumbers[13]! = 1012
    rw [holo_numbers_code168]
    decide
  · exact row_decode_of_list_query directData 1012 (sortPair 17 26) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 17 26) 10 0 2 10 168
      masks017 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[168]!.signs[13]! = 1
    rw [holo_signs_code168]
    decide
  · exact Or.inl rfl

theorem holo_rows_code168 :
    ∀ i : Fin ((holoCoordinates directData).gram 168).dimension,
      HoloRowSound directData (168 : Fin 256) i := by
  apply holo_rows_of_natural directData 168 14 holo_dimension_code168
  intro j
  fin_cases j
  · exact holo_row_code168_index000
  · exact holo_row_code168_index001
  · exact holo_row_code168_index002
  · exact holo_row_code168_index003
  · exact holo_row_code168_index004
  · exact holo_row_code168_index005
  · exact holo_row_code168_index006
  · exact holo_row_code168_index007
  · exact holo_row_code168_index008
  · exact holo_row_code168_index009
  · exact holo_row_code168_index010
  · exact holo_row_code168_index011
  · exact holo_row_code168_index012
  · exact holo_row_code168_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code168_index000 :
    MixedNaturalRow directData (168 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 168 0 32 (0,32) 1
  · change directData.mixedMaps[168]!.pairNumbers[0]! = 32
    rw [mixed_numbers_code168]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (0,32) 0 0 8 10 168
      masks000 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[168]!.signs[0]! = 1
    rw [mixed_signs_code168]
    decide
  · exact Or.inl rfl

theorem mixed_row_code168_index001 :
    MixedNaturalRow directData (168 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 168 1 164 (2,30) 1
  · change directData.mixedMaps[168]!.pairNumbers[1]! = 164
    rw [mixed_numbers_code168]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (2,30) 8 8 0 2 168
      masks002 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[168]!.signs[1]! = 1
    rw [mixed_signs_code168]
    decide
  · exact Or.inl rfl

theorem mixed_row_code168_index002 :
    MixedNaturalRow directData (168 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 168 2 436 (6,34) 1
  · change directData.mixedMaps[168]!.pairNumbers[2]! = 436
    rw [mixed_numbers_code168]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (6,34) 12 8 4 2 168
      masks006 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[168]!.signs[2]! = 1
    rw [mixed_signs_code168]
    decide
  · exact Or.inl rfl

theorem mixed_row_code168_index003 :
    MixedNaturalRow directData (168 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 168 3 705 (10,35) 1
  · change directData.mixedMaps[168]!.pairNumbers[3]! = 705
    rw [mixed_numbers_code168]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (10,35) 12 12 4 6 168
      masks010 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[168]!.signs[3]! = 1
    rw [mixed_signs_code168]
    decide
  · exact Or.inl rfl

theorem mixed_row_code168_index004 :
    MixedNaturalRow directData (168 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 168 4 974 (14,36) 1
  · change directData.mixedMaps[168]!.pairNumbers[4]! = 974
    rw [mixed_numbers_code168]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (14,36) 8 12 0 6 168
      masks014 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[168]!.signs[4]! = 1
    rw [mixed_signs_code168]
    decide
  · exact Or.inl rfl

theorem mixed_row_code168_index005 :
    MixedNaturalRow directData (168 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 168 5 2659 (39,46) 1
  · change directData.mixedMaps[168]!.pairNumbers[5]! = 2659
    rw [mixed_numbers_code168]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (39,46) 9 8 1 2 168
      masks039 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[168]!.signs[5]! = 1
    rw [mixed_signs_code168]
    decide
  · exact Or.inl rfl

theorem mixed_row_code168_index006 :
    MixedNaturalRow directData (168 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 168 6 3339 (49,56) 1
  · change directData.mixedMaps[168]!.pairNumbers[6]! = 3339
    rw [mixed_numbers_code168]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (49,56) 9 9 1 3 168
      masks049 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[168]!.signs[6]! = 1
    rw [mixed_signs_code168]
    decide
  · exact Or.inl rfl

theorem mixed_row_code168_index007 :
    MixedNaturalRow directData (168 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 168 7 4019 (59,66) 1
  · change directData.mixedMaps[168]!.pairNumbers[7]! = 4019
    rw [mixed_numbers_code168]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (59,66) 8 9 0 3 168
      masks059 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[168]!.signs[7]! = 1
    rw [mixed_signs_code168]
    decide
  · exact Or.inl rfl

theorem mixed_row_code168_index008 :
    MixedNaturalRow directData (168 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 168 8 100 (1,33) (-1)
  · change directData.mixedMaps[168]!.pairNumbers[8]! = 100
    rw [mixed_numbers_code168]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (1,33) 8 0 0 10 168
      masks001 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[168]!.signs[8]! = (-1)
    rw [mixed_signs_code168]
    decide
  · exact Or.inr rfl

theorem mixed_row_code168_index009 :
    MixedNaturalRow directData (168 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 168 9 232 (3,31) (-1)
  · change directData.mixedMaps[168]!.pairNumbers[9]! = 232
    rw [mixed_numbers_code168]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (3,31) 0 8 8 2 168
      masks003 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[168]!.signs[9]! = (-1)
    rw [mixed_signs_code168]
    decide
  · exact Or.inr rfl

theorem mixed_row_code168_index010 :
    MixedNaturalRow directData (168 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 168 10 2012 (30,2) 1
  · change directData.mixedMaps[168]!.pairNumbers[10]! = 2012
    rw [mixed_numbers_code168]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (30,2) 0 2 8 8 168
      masks030 masks002 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[168]!.signs[10]! = 1
    rw [mixed_signs_code168]
    decide
  · exact Or.inl rfl

theorem mixed_row_code168_index011 :
    MixedNaturalRow directData (168 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 168 11 2284 (34,6) 1
  · change directData.mixedMaps[168]!.pairNumbers[11]! = 2284
    rw [mixed_numbers_code168]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (34,6) 4 2 12 8 168
      masks034 masks006 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[168]!.signs[11]! = 1
    rw [mixed_signs_code168]
    decide
  · exact Or.inl rfl

theorem mixed_row_code168_index012 :
    MixedNaturalRow directData (168 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 168 12 2355 (35,10) 1
  · change directData.mixedMaps[168]!.pairNumbers[12]! = 2355
    rw [mixed_numbers_code168]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (35,10) 4 6 12 12 168
      masks035 masks010 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[168]!.signs[12]! = 1
    rw [mixed_signs_code168]
    decide
  · exact Or.inl rfl

theorem mixed_row_code168_index013 :
    MixedNaturalRow directData (168 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 168 13 2426 (36,14) 1
  · change directData.mixedMaps[168]!.pairNumbers[13]! = 2426
    rw [mixed_numbers_code168]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (36,14) 0 6 8 12 168
      masks036 masks014 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[168]!.signs[13]! = 1
    rw [mixed_signs_code168]
    decide
  · exact Or.inl rfl

theorem mixed_row_code168_index014 :
    MixedNaturalRow directData (168 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 168 14 3121 (46,39) 1
  · change directData.mixedMaps[168]!.pairNumbers[14]! = 3121
    rw [mixed_numbers_code168]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (46,39) 1 2 9 8 168
      masks046 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[168]!.signs[14]! = 1
    rw [mixed_signs_code168]
    decide
  · exact Or.inl rfl

theorem mixed_row_code168_index015 :
    MixedNaturalRow directData (168 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 168 15 3801 (56,49) 1
  · change directData.mixedMaps[168]!.pairNumbers[15]! = 3801
    rw [mixed_numbers_code168]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (56,49) 1 3 9 9 168
      masks056 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[168]!.signs[15]! = 1
    rw [mixed_signs_code168]
    decide
  · exact Or.inl rfl

theorem mixed_row_code168_index016 :
    MixedNaturalRow directData (168 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 168 16 4481 (66,59) 1
  · change directData.mixedMaps[168]!.pairNumbers[16]! = 4481
    rw [mixed_numbers_code168]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (66,59) 0 3 8 9 168
      masks066 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[168]!.signs[16]! = 1
    rw [mixed_signs_code168]
    decide
  · exact Or.inl rfl

theorem mixed_row_code168_index017 :
    MixedNaturalRow directData (168 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 168 17 2144 (32,0) 1
  · change directData.mixedMaps[168]!.pairNumbers[17]! = 2144
    rw [mixed_numbers_code168]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (32,0) 8 10 0 0 168
      masks032 masks000 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[168]!.signs[17]! = 1
    rw [mixed_signs_code168]
    decide
  · exact Or.inl rfl

theorem mixed_row_code168_index018 :
    MixedNaturalRow directData (168 : Fin 256) 18 := by
  apply mixed_natural_row_of_queries directData 168 18 2080 (31,3) (-1)
  · change directData.mixedMaps[168]!.pairNumbers[18]! = 2080
    rw [mixed_numbers_code168]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (31,3) 8 2 0 8 168
      masks031 masks003 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[168]!.signs[18]! = (-1)
    rw [mixed_signs_code168]
    decide
  · exact Or.inr rfl

theorem mixed_row_code168_index019 :
    MixedNaturalRow directData (168 : Fin 256) 19 := by
  apply mixed_natural_row_of_queries directData 168 19 2212 (33,1) (-1)
  · change directData.mixedMaps[168]!.pairNumbers[19]! = 2212
    rw [mixed_numbers_code168]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (33,1) 0 10 8 0 168
      masks033 masks001 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[168]!.signs[19]! = (-1)
    rw [mixed_signs_code168]
    decide
  · exact Or.inr rfl

theorem mixed_row_code168_index020 :
    MixedNaturalRow directData (168 : Fin 256) 20 := by
  apply mixed_natural_row_of_queries directData 168 20 1559 (23,18) (-1)
  · change directData.mixedMaps[168]!.pairNumbers[20]! = 1559
    rw [mixed_numbers_code168]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (23,18) 2 2 10 8 168
      masks023 masks018 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[168]!.signs[20]! = (-1)
    rw [mixed_signs_code168]
    decide
  · exact Or.inr rfl

theorem mixed_row_code168_index021 :
    MixedNaturalRow directData (168 : Fin 256) 21 := by
  apply mixed_natural_row_of_queries directData 168 21 1691 (25,16) (-1)
  · change directData.mixedMaps[168]!.pairNumbers[21]! = 1691
    rw [mixed_numbers_code168]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (25,16) 10 10 2 0 168
      masks025 masks016 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[168]!.signs[21]! = (-1)
    rw [mixed_signs_code168]
    decide
  · exact Or.inr rfl

theorem mixed_row_code168_index022 :
    MixedNaturalRow directData (168 : Fin 256) 22 := by
  apply mixed_natural_row_of_queries directData 168 22 1627 (24,19) 1
  · change directData.mixedMaps[168]!.pairNumbers[22]! = 1627
    rw [mixed_numbers_code168]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (24,19) 10 2 2 8 168
      masks024 masks019 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[168]!.signs[22]! = 1
    rw [mixed_signs_code168]
    decide
  · exact Or.inl rfl

theorem mixed_row_code168_index023 :
    MixedNaturalRow directData (168 : Fin 256) 23 := by
  apply mixed_natural_row_of_queries directData 168 23 1759 (26,17) 1
  · change directData.mixedMaps[168]!.pairNumbers[23]! = 1759
    rw [mixed_numbers_code168]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (26,17) 2 10 10 0 168
      masks026 masks017 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[168]!.signs[23]! = 1
    rw [mixed_signs_code168]
    decide
  · exact Or.inl rfl

theorem mixed_row_code168_index024 :
    MixedNaturalRow directData (168 : Fin 256) 24 := by
  apply mixed_natural_row_of_queries directData 168 24 1097 (16,25) (-1)
  · change directData.mixedMaps[168]!.pairNumbers[24]! = 1097
    rw [mixed_numbers_code168]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (16,25) 2 0 10 10 168
      masks016 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[168]!.signs[24]! = (-1)
    rw [mixed_signs_code168]
    decide
  · exact Or.inr rfl

theorem mixed_row_code168_index025 :
    MixedNaturalRow directData (168 : Fin 256) 25 := by
  apply mixed_natural_row_of_queries directData 168 25 1229 (18,23) (-1)
  · change directData.mixedMaps[168]!.pairNumbers[25]! = 1229
    rw [mixed_numbers_code168]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (18,23) 10 8 2 2 168
      masks018 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[168]!.signs[25]! = (-1)
    rw [mixed_signs_code168]
    decide
  · exact Or.inr rfl

theorem mixed_row_code168_index026 :
    MixedNaturalRow directData (168 : Fin 256) 26 := by
  apply mixed_natural_row_of_queries directData 168 26 1165 (17,26) 1
  · change directData.mixedMaps[168]!.pairNumbers[26]! = 1165
    rw [mixed_numbers_code168]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (17,26) 10 0 2 10 168
      masks017 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[168]!.signs[26]! = 1
    rw [mixed_signs_code168]
    decide
  · exact Or.inl rfl

theorem mixed_row_code168_index027 :
    MixedNaturalRow directData (168 : Fin 256) 27 := by
  apply mixed_natural_row_of_queries directData 168 27 1297 (19,24) 1
  · change directData.mixedMaps[168]!.pairNumbers[27]! = 1297
    rw [mixed_numbers_code168]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (19,24) 2 8 10 2 168
      masks019 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[168]!.signs[27]! = 1
    rw [mixed_signs_code168]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code168 :
    ∀ i : Fin ((mixedCoordinates directData).gram 168).dimension,
      MixedRowSound directData (168 : Fin 256) i := by
  apply mixed_rows_of_natural directData 168 28 mixed_dimension_code168
  intro j
  fin_cases j
  · exact mixed_row_code168_index000
  · exact mixed_row_code168_index001
  · exact mixed_row_code168_index002
  · exact mixed_row_code168_index003
  · exact mixed_row_code168_index004
  · exact mixed_row_code168_index005
  · exact mixed_row_code168_index006
  · exact mixed_row_code168_index007
  · exact mixed_row_code168_index008
  · exact mixed_row_code168_index009
  · exact mixed_row_code168_index010
  · exact mixed_row_code168_index011
  · exact mixed_row_code168_index012
  · exact mixed_row_code168_index013
  · exact mixed_row_code168_index014
  · exact mixed_row_code168_index015
  · exact mixed_row_code168_index016
  · exact mixed_row_code168_index017
  · exact mixed_row_code168_index018
  · exact mixed_row_code168_index019
  · exact mixed_row_code168_index020
  · exact mixed_row_code168_index021
  · exact mixed_row_code168_index022
  · exact mixed_row_code168_index023
  · exact mixed_row_code168_index024
  · exact mixed_row_code168_index025
  · exact mixed_row_code168_index026
  · exact mixed_row_code168_index027

end PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data
