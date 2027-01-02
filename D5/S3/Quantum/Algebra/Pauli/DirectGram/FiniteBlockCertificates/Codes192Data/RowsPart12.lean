/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/RowsPart12
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/RowsPart12.holo_row_code204_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes192Data.FactsPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code204_index000 :
    HoloNaturalRow directData (204 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 204 0 10 (sortPair 0 10) 1
  · change directData.holoMaps[204]!.pairNumbers[0]! = 10
    rw [holo_numbers_code204]
    decide
  · exact row_decode_of_list_query directData 10 (sortPair 0 10) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 10) 0 0 12 12 204
      masks000 masks010 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[204]!.signs[0]! = 1
    rw [holo_signs_code204]
    decide
  · exact Or.inl rfl

theorem holo_row_code204_index001 :
    HoloNaturalRow directData (204 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 204 1 139 (sortPair 2 8) 1
  · change directData.holoMaps[204]!.pairNumbers[1]! = 139
    rw [holo_numbers_code204]
    decide
  · exact row_decode_of_list_query directData 139 (sortPair 2 8) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 8) 8 8 4 4 204
      masks002 masks008 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[204]!.signs[1]! = 1
    rw [holo_signs_code204]
    decide
  · exact Or.inl rfl

theorem holo_row_code204_index002 :
    HoloNaturalRow directData (204 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 204 2 1056 (sortPair 18 21) 1
  · change directData.holoMaps[204]!.pairNumbers[2]! = 1056
    rw [holo_numbers_code204]
    decide
  · exact row_decode_of_list_query directData 1056 (sortPair 18 21) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 18 21) 10 8 6 4 204
      masks018 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[204]!.signs[2]! = 1
    rw [holo_signs_code204]
    decide
  · exact Or.inl rfl

theorem holo_row_code204_index003 :
    HoloNaturalRow directData (204 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 204 3 1378 (sortPair 25 28) 1
  · change directData.holoMaps[204]!.pairNumbers[3]! = 1378
    rw [holo_numbers_code204]
    decide
  · exact row_decode_of_list_query directData 1378 (sortPair 25 28) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 25 28) 10 10 6 6 204
      masks025 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[204]!.signs[3]! = 1
    rw [holo_signs_code204]
    decide
  · exact Or.inl rfl

theorem holo_row_code204_index004 :
    HoloNaturalRow directData (204 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 204 4 1651 (sortPair 32 35) 1
  · change directData.holoMaps[204]!.pairNumbers[4]! = 1651
    rw [holo_numbers_code204]
    decide
  · exact row_decode_of_list_query directData 1651 (sortPair 32 35) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 32 35) 8 10 4 6 204
      masks032 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[204]!.signs[4]! = 1
    rw [holo_signs_code204]
    decide
  · exact Or.inl rfl

theorem holo_row_code204_index005 :
    HoloNaturalRow directData (204 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 204 5 1875 (sortPair 39 42) 1
  · change directData.holoMaps[204]!.pairNumbers[5]! = 1875
    rw [holo_numbers_code204]
    decide
  · exact row_decode_of_list_query directData 1875 (sortPair 39 42) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 39 42) 9 8 5 4 204
      masks039 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[204]!.signs[5]! = 1
    rw [holo_signs_code204]
    decide
  · exact Or.inl rfl

theorem holo_row_code204_index006 :
    HoloNaturalRow directData (204 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 204 6 2110 (sortPair 49 52) 1
  · change directData.holoMaps[204]!.pairNumbers[6]! = 2110
    rw [holo_numbers_code204]
    decide
  · exact row_decode_of_list_query directData 2110 (sortPair 49 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 49 52) 9 9 5 5 204
      masks049 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[204]!.signs[6]! = 1
    rw [holo_signs_code204]
    decide
  · exact Or.inl rfl

theorem holo_row_code204_index007 :
    HoloNaturalRow directData (204 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 204 7 2245 (sortPair 59 62) 1
  · change directData.holoMaps[204]!.pairNumbers[7]! = 2245
    rw [holo_numbers_code204]
    decide
  · exact row_decode_of_list_query directData 2245 (sortPair 59 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 59 62) 8 9 4 5 204
      masks059 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[204]!.signs[7]! = 1
    rw [holo_signs_code204]
    decide
  · exact Or.inl rfl

theorem holo_row_code204_index008 :
    HoloNaturalRow directData (204 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 204 8 77 (sortPair 1 11) (-1)
  · change directData.holoMaps[204]!.pairNumbers[8]! = 77
    rw [holo_numbers_code204]
    decide
  · exact row_decode_of_list_query directData 77 (sortPair 1 11) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 11) 8 0 4 12 204
      masks001 masks011 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[204]!.signs[8]! = (-1)
    rw [holo_signs_code204]
    decide
  · exact Or.inr rfl

theorem holo_row_code204_index009 :
    HoloNaturalRow directData (204 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 204 9 204 (sortPair 3 9) (-1)
  · change directData.holoMaps[204]!.pairNumbers[9]! = 204
    rw [holo_numbers_code204]
    decide
  · exact row_decode_of_list_query directData 204 (sortPair 3 9) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 9) 0 8 12 4 204
      masks003 masks009 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[204]!.signs[9]! = (-1)
    rw [holo_signs_code204]
    decide
  · exact Or.inr rfl

theorem holo_row_code204_index010 :
    HoloNaturalRow directData (204 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 204 10 272 (sortPair 4 14) (-1)
  · change directData.holoMaps[204]!.pairNumbers[10]! = 272
    rw [holo_numbers_code204]
    decide
  · exact row_decode_of_list_query directData 272 (sortPair 4 14) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 14) 4 0 8 12 204
      masks004 masks014 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[204]!.signs[10]! = (-1)
    rw [holo_signs_code204]
    decide
  · exact Or.inr rfl

theorem holo_row_code204_index011 :
    HoloNaturalRow directData (204 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 204 11 393 (sortPair 6 12) (-1)
  · change directData.holoMaps[204]!.pairNumbers[11]! = 393
    rw [holo_numbers_code204]
    decide
  · exact row_decode_of_list_query directData 393 (sortPair 6 12) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 12) 12 8 0 4 204
      masks006 masks012 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[204]!.signs[11]! = (-1)
    rw [holo_signs_code204]
    decide
  · exact Or.inr rfl

theorem holo_row_code204_index012 :
    HoloNaturalRow directData (204 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 204 12 335 (sortPair 5 15) 1
  · change directData.holoMaps[204]!.pairNumbers[12]! = 335
    rw [holo_numbers_code204]
    decide
  · exact row_decode_of_list_query directData 335 (sortPair 5 15) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 15) 12 0 0 12 204
      masks005 masks015 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[204]!.signs[12]! = 1
    rw [holo_signs_code204]
    decide
  · exact Or.inl rfl

theorem holo_row_code204_index013 :
    HoloNaturalRow directData (204 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 204 13 454 (sortPair 7 13) 1
  · change directData.holoMaps[204]!.pairNumbers[13]! = 454
    rw [holo_numbers_code204]
    decide
  · exact row_decode_of_list_query directData 454 (sortPair 7 13) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 13) 4 8 8 4 204
      masks007 masks013 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[204]!.signs[13]! = 1
    rw [holo_signs_code204]
    decide
  · exact Or.inl rfl

theorem holo_rows_code204 :
    ∀ i : Fin ((holoCoordinates directData).gram 204).dimension,
      HoloRowSound directData (204 : Fin 256) i := by
  apply holo_rows_of_natural directData 204 14 holo_dimension_code204
  intro j
  fin_cases j
  · exact holo_row_code204_index000
  · exact holo_row_code204_index001
  · exact holo_row_code204_index002
  · exact holo_row_code204_index003
  · exact holo_row_code204_index004
  · exact holo_row_code204_index005
  · exact holo_row_code204_index006
  · exact holo_row_code204_index007
  · exact holo_row_code204_index008
  · exact holo_row_code204_index009
  · exact holo_row_code204_index010
  · exact holo_row_code204_index011
  · exact holo_row_code204_index012
  · exact holo_row_code204_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code204_index000 :
    MixedNaturalRow directData (204 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 204 0 10 (0,10) 1
  · change directData.mixedMaps[204]!.pairNumbers[0]! = 10
    rw [mixed_numbers_code204]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (0,10) 0 0 12 12 204
      masks000 masks010 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[204]!.signs[0]! = 1
    rw [mixed_signs_code204]
    decide
  · exact Or.inl rfl

theorem mixed_row_code204_index001 :
    MixedNaturalRow directData (204 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 204 1 142 (2,8) 1
  · change directData.mixedMaps[204]!.pairNumbers[1]! = 142
    rw [mixed_numbers_code204]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (2,8) 8 8 4 4 204
      masks002 masks008 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[204]!.signs[1]! = 1
    rw [mixed_signs_code204]
    decide
  · exact Or.inl rfl

theorem mixed_row_code204_index002 :
    MixedNaturalRow directData (204 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 204 2 1227 (18,21) 1
  · change directData.mixedMaps[204]!.pairNumbers[2]! = 1227
    rw [mixed_numbers_code204]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (18,21) 10 8 6 4 204
      masks018 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[204]!.signs[2]! = 1
    rw [mixed_signs_code204]
    decide
  · exact Or.inl rfl

theorem mixed_row_code204_index003 :
    MixedNaturalRow directData (204 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 204 3 1703 (25,28) 1
  · change directData.mixedMaps[204]!.pairNumbers[3]! = 1703
    rw [mixed_numbers_code204]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (25,28) 10 10 6 6 204
      masks025 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[204]!.signs[3]! = 1
    rw [mixed_signs_code204]
    decide
  · exact Or.inl rfl

theorem mixed_row_code204_index004 :
    MixedNaturalRow directData (204 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 204 4 2179 (32,35) 1
  · change directData.mixedMaps[204]!.pairNumbers[4]! = 2179
    rw [mixed_numbers_code204]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (32,35) 8 10 4 6 204
      masks032 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[204]!.signs[4]! = 1
    rw [mixed_signs_code204]
    decide
  · exact Or.inl rfl

theorem mixed_row_code204_index005 :
    MixedNaturalRow directData (204 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 204 5 2655 (39,42) 1
  · change directData.mixedMaps[204]!.pairNumbers[5]! = 2655
    rw [mixed_numbers_code204]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (39,42) 9 8 5 4 204
      masks039 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[204]!.signs[5]! = 1
    rw [mixed_signs_code204]
    decide
  · exact Or.inl rfl

theorem mixed_row_code204_index006 :
    MixedNaturalRow directData (204 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 204 6 3335 (49,52) 1
  · change directData.mixedMaps[204]!.pairNumbers[6]! = 3335
    rw [mixed_numbers_code204]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (49,52) 9 9 5 5 204
      masks049 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[204]!.signs[6]! = 1
    rw [mixed_signs_code204]
    decide
  · exact Or.inl rfl

theorem mixed_row_code204_index007 :
    MixedNaturalRow directData (204 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 204 7 4015 (59,62) 1
  · change directData.mixedMaps[204]!.pairNumbers[7]! = 4015
    rw [mixed_numbers_code204]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (59,62) 8 9 4 5 204
      masks059 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[204]!.signs[7]! = 1
    rw [mixed_signs_code204]
    decide
  · exact Or.inl rfl

theorem mixed_row_code204_index008 :
    MixedNaturalRow directData (204 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 204 8 78 (1,11) (-1)
  · change directData.mixedMaps[204]!.pairNumbers[8]! = 78
    rw [mixed_numbers_code204]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (1,11) 8 0 4 12 204
      masks001 masks011 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[204]!.signs[8]! = (-1)
    rw [mixed_signs_code204]
    decide
  · exact Or.inr rfl

theorem mixed_row_code204_index009 :
    MixedNaturalRow directData (204 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 204 9 210 (3,9) (-1)
  · change directData.mixedMaps[204]!.pairNumbers[9]! = 210
    rw [mixed_numbers_code204]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (3,9) 0 8 12 4 204
      masks003 masks009 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[204]!.signs[9]! = (-1)
    rw [mixed_signs_code204]
    decide
  · exact Or.inr rfl

theorem mixed_row_code204_index010 :
    MixedNaturalRow directData (204 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 204 10 538 (8,2) 1
  · change directData.mixedMaps[204]!.pairNumbers[10]! = 538
    rw [mixed_numbers_code204]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (8,2) 4 4 8 8 204
      masks008 masks002 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[204]!.signs[10]! = 1
    rw [mixed_signs_code204]
    decide
  · exact Or.inl rfl

theorem mixed_row_code204_index011 :
    MixedNaturalRow directData (204 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 204 11 1425 (21,18) 1
  · change directData.mixedMaps[204]!.pairNumbers[11]! = 1425
    rw [mixed_numbers_code204]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (21,18) 6 4 10 8 204
      masks021 masks018 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[204]!.signs[11]! = 1
    rw [mixed_signs_code204]
    decide
  · exact Or.inl rfl

theorem mixed_row_code204_index012 :
    MixedNaturalRow directData (204 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 204 12 1901 (28,25) 1
  · change directData.mixedMaps[204]!.pairNumbers[12]! = 1901
    rw [mixed_numbers_code204]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (28,25) 6 6 10 10 204
      masks028 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[204]!.signs[12]! = 1
    rw [mixed_signs_code204]
    decide
  · exact Or.inl rfl

theorem mixed_row_code204_index013 :
    MixedNaturalRow directData (204 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 204 13 2377 (35,32) 1
  · change directData.mixedMaps[204]!.pairNumbers[13]! = 2377
    rw [mixed_numbers_code204]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (35,32) 4 6 8 10 204
      masks035 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[204]!.signs[13]! = 1
    rw [mixed_signs_code204]
    decide
  · exact Or.inl rfl

theorem mixed_row_code204_index014 :
    MixedNaturalRow directData (204 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 204 14 2853 (42,39) 1
  · change directData.mixedMaps[204]!.pairNumbers[14]! = 2853
    rw [mixed_numbers_code204]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (42,39) 5 4 9 8 204
      masks042 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[204]!.signs[14]! = 1
    rw [mixed_signs_code204]
    decide
  · exact Or.inl rfl

theorem mixed_row_code204_index015 :
    MixedNaturalRow directData (204 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 204 15 3533 (52,49) 1
  · change directData.mixedMaps[204]!.pairNumbers[15]! = 3533
    rw [mixed_numbers_code204]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (52,49) 5 5 9 9 204
      masks052 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[204]!.signs[15]! = 1
    rw [mixed_signs_code204]
    decide
  · exact Or.inl rfl

theorem mixed_row_code204_index016 :
    MixedNaturalRow directData (204 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 204 16 4213 (62,59) 1
  · change directData.mixedMaps[204]!.pairNumbers[16]! = 4213
    rw [mixed_numbers_code204]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (62,59) 4 5 8 9 204
      masks062 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[204]!.signs[16]! = 1
    rw [mixed_signs_code204]
    decide
  · exact Or.inl rfl

theorem mixed_row_code204_index017 :
    MixedNaturalRow directData (204 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 204 17 670 (10,0) 1
  · change directData.mixedMaps[204]!.pairNumbers[17]! = 670
    rw [mixed_numbers_code204]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (10,0) 12 12 0 0 204
      masks010 masks000 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[204]!.signs[17]! = 1
    rw [mixed_signs_code204]
    decide
  · exact Or.inl rfl

theorem mixed_row_code204_index018 :
    MixedNaturalRow directData (204 : Fin 256) 18 := by
  apply mixed_natural_row_of_queries directData 204 18 606 (9,3) (-1)
  · change directData.mixedMaps[204]!.pairNumbers[18]! = 606
    rw [mixed_numbers_code204]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (9,3) 12 4 0 8 204
      masks009 masks003 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[204]!.signs[18]! = (-1)
    rw [mixed_signs_code204]
    decide
  · exact Or.inr rfl

theorem mixed_row_code204_index019 :
    MixedNaturalRow directData (204 : Fin 256) 19 := by
  apply mixed_natural_row_of_queries directData 204 19 738 (11,1) (-1)
  · change directData.mixedMaps[204]!.pairNumbers[19]! = 738
    rw [mixed_numbers_code204]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (11,1) 4 12 8 0 204
      masks011 masks001 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[204]!.signs[19]! = (-1)
    rw [mixed_signs_code204]
    decide
  · exact Or.inr rfl

theorem mixed_row_code204_index020 :
    MixedNaturalRow directData (204 : Fin 256) 20 := by
  apply mixed_natural_row_of_queries directData 204 20 282 (4,14) (-1)
  · change directData.mixedMaps[204]!.pairNumbers[20]! = 282
    rw [mixed_numbers_code204]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (4,14) 4 0 8 12 204
      masks004 masks014 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[204]!.signs[20]! = (-1)
    rw [mixed_signs_code204]
    decide
  · exact Or.inr rfl

theorem mixed_row_code204_index021 :
    MixedNaturalRow directData (204 : Fin 256) 21 := by
  apply mixed_natural_row_of_queries directData 204 21 414 (6,12) (-1)
  · change directData.mixedMaps[204]!.pairNumbers[21]! = 414
    rw [mixed_numbers_code204]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (6,12) 12 8 0 4 204
      masks006 masks012 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[204]!.signs[21]! = (-1)
    rw [mixed_signs_code204]
    decide
  · exact Or.inr rfl

theorem mixed_row_code204_index022 :
    MixedNaturalRow directData (204 : Fin 256) 22 := by
  apply mixed_natural_row_of_queries directData 204 22 350 (5,15) 1
  · change directData.mixedMaps[204]!.pairNumbers[22]! = 350
    rw [mixed_numbers_code204]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (5,15) 12 0 0 12 204
      masks005 masks015 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[204]!.signs[22]! = 1
    rw [mixed_signs_code204]
    decide
  · exact Or.inl rfl

theorem mixed_row_code204_index023 :
    MixedNaturalRow directData (204 : Fin 256) 23 := by
  apply mixed_natural_row_of_queries directData 204 23 482 (7,13) 1
  · change directData.mixedMaps[204]!.pairNumbers[23]! = 482
    rw [mixed_numbers_code204]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (7,13) 4 8 8 4 204
      masks007 masks013 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[204]!.signs[23]! = 1
    rw [mixed_signs_code204]
    decide
  · exact Or.inl rfl

theorem mixed_row_code204_index024 :
    MixedNaturalRow directData (204 : Fin 256) 24 := by
  apply mixed_natural_row_of_queries directData 204 24 810 (12,6) (-1)
  · change directData.mixedMaps[204]!.pairNumbers[24]! = 810
    rw [mixed_numbers_code204]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (12,6) 0 4 12 8 204
      masks012 masks006 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[204]!.signs[24]! = (-1)
    rw [mixed_signs_code204]
    decide
  · exact Or.inr rfl

theorem mixed_row_code204_index025 :
    MixedNaturalRow directData (204 : Fin 256) 25 := by
  apply mixed_natural_row_of_queries directData 204 25 942 (14,4) (-1)
  · change directData.mixedMaps[204]!.pairNumbers[25]! = 942
    rw [mixed_numbers_code204]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (14,4) 8 12 4 0 204
      masks014 masks004 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[204]!.signs[25]! = (-1)
    rw [mixed_signs_code204]
    decide
  · exact Or.inr rfl

theorem mixed_row_code204_index026 :
    MixedNaturalRow directData (204 : Fin 256) 26 := by
  apply mixed_natural_row_of_queries directData 204 26 878 (13,7) 1
  · change directData.mixedMaps[204]!.pairNumbers[26]! = 878
    rw [mixed_numbers_code204]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (13,7) 8 4 4 8 204
      masks013 masks007 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[204]!.signs[26]! = 1
    rw [mixed_signs_code204]
    decide
  · exact Or.inl rfl

theorem mixed_row_code204_index027 :
    MixedNaturalRow directData (204 : Fin 256) 27 := by
  apply mixed_natural_row_of_queries directData 204 27 1010 (15,5) 1
  · change directData.mixedMaps[204]!.pairNumbers[27]! = 1010
    rw [mixed_numbers_code204]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (15,5) 0 12 12 0 204
      masks015 masks005 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[204]!.signs[27]! = 1
    rw [mixed_signs_code204]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code204 :
    ∀ i : Fin ((mixedCoordinates directData).gram 204).dimension,
      MixedRowSound directData (204 : Fin 256) i := by
  apply mixed_rows_of_natural directData 204 28 mixed_dimension_code204
  intro j
  fin_cases j
  · exact mixed_row_code204_index000
  · exact mixed_row_code204_index001
  · exact mixed_row_code204_index002
  · exact mixed_row_code204_index003
  · exact mixed_row_code204_index004
  · exact mixed_row_code204_index005
  · exact mixed_row_code204_index006
  · exact mixed_row_code204_index007
  · exact mixed_row_code204_index008
  · exact mixed_row_code204_index009
  · exact mixed_row_code204_index010
  · exact mixed_row_code204_index011
  · exact mixed_row_code204_index012
  · exact mixed_row_code204_index013
  · exact mixed_row_code204_index014
  · exact mixed_row_code204_index015
  · exact mixed_row_code204_index016
  · exact mixed_row_code204_index017
  · exact mixed_row_code204_index018
  · exact mixed_row_code204_index019
  · exact mixed_row_code204_index020
  · exact mixed_row_code204_index021
  · exact mixed_row_code204_index022
  · exact mixed_row_code204_index023
  · exact mixed_row_code204_index024
  · exact mixed_row_code204_index025
  · exact mixed_row_code204_index026
  · exact mixed_row_code204_index027

end PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data
