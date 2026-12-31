/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/RowsPart03
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/RowsPart03.holo_row_code051_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes048Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code051_index000 :
    HoloNaturalRow directData (51 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 51 0 55 (sortPair 0 55) 1
  · change directData.holoMaps[51]!.pairNumbers[0]! = 55
    rw [holo_numbers_code051]
    decide
  · exact row_decode_of_list_query directData 55 (sortPair 0 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 55) 0 0 3 3 51
      masks000 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[51]!.signs[0]! = 1
    rw [holo_signs_code051]
    decide
  · exact Or.inl rfl

theorem holo_row_code051_index001 :
    HoloNaturalRow directData (51 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 51 1 1312 (sortPair 23 47) 1
  · change directData.holoMaps[51]!.pairNumbers[1]! = 1312
    rw [holo_numbers_code051]
    decide
  · exact row_decode_of_list_query directData 1312 (sortPair 23 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 23 47) 2 2 1 1 51
      masks023 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[51]!.signs[1]! = 1
    rw [holo_signs_code051]
    decide
  · exact Or.inl rfl

theorem holo_row_code051_index002 :
    HoloNaturalRow directData (51 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 51 2 1356 (sortPair 24 48) 1
  · change directData.holoMaps[51]!.pairNumbers[2]! = 1356
    rw [holo_numbers_code051]
    decide
  · exact row_decode_of_list_query directData 1356 (sortPair 24 48) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 24 48) 10 2 9 1 51
      masks024 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[51]!.signs[2]! = 1
    rw [holo_signs_code051]
    decide
  · exact Or.inl rfl

theorem holo_row_code051_index003 :
    HoloNaturalRow directData (51 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 51 3 1399 (sortPair 25 49) 1
  · change directData.holoMaps[51]!.pairNumbers[3]! = 1399
    rw [holo_numbers_code051]
    decide
  · exact row_decode_of_list_query directData 1399 (sortPair 25 49) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 25 49) 10 10 9 9 51
      masks025 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[51]!.signs[3]! = 1
    rw [holo_signs_code051]
    decide
  · exact Or.inl rfl

theorem holo_row_code051_index004 :
    HoloNaturalRow directData (51 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 51 4 1441 (sortPair 26 50) 1
  · change directData.holoMaps[51]!.pairNumbers[4]! = 1441
    rw [holo_numbers_code051]
    decide
  · exact row_decode_of_list_query directData 1441 (sortPair 26 50) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 26 50) 2 10 1 9 51
      masks026 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[51]!.signs[4]! = 1
    rw [holo_signs_code051]
    decide
  · exact Or.inl rfl

theorem holo_row_code051_index005 :
    HoloNaturalRow directData (51 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 51 5 1482 (sortPair 27 51) 1
  · change directData.holoMaps[51]!.pairNumbers[5]! = 1482
    rw [holo_numbers_code051]
    decide
  · exact row_decode_of_list_query directData 1482 (sortPair 27 51) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 27 51) 6 2 5 1 51
      masks027 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[51]!.signs[5]! = 1
    rw [holo_signs_code051]
    decide
  · exact Or.inl rfl

theorem holo_row_code051_index006 :
    HoloNaturalRow directData (51 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 51 6 1522 (sortPair 28 52) 1
  · change directData.holoMaps[51]!.pairNumbers[6]! = 1522
    rw [holo_numbers_code051]
    decide
  · exact row_decode_of_list_query directData 1522 (sortPair 28 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 28 52) 6 6 5 5 51
      masks028 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[51]!.signs[6]! = 1
    rw [holo_signs_code051]
    decide
  · exact Or.inl rfl

theorem holo_row_code051_index007 :
    HoloNaturalRow directData (51 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 51 7 1561 (sortPair 29 53) 1
  · change directData.holoMaps[51]!.pairNumbers[7]! = 1561
    rw [holo_numbers_code051]
    decide
  · exact row_decode_of_list_query directData 1561 (sortPair 29 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 29 53) 2 6 1 5 51
      masks029 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[51]!.signs[7]! = 1
    rw [holo_signs_code051]
    decide
  · exact Or.inl rfl

theorem holo_row_code051_index008 :
    HoloNaturalRow directData (51 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 51 8 992 (sortPair 16 56) (-1)
  · change directData.holoMaps[51]!.pairNumbers[8]! = 992
    rw [holo_numbers_code051]
    decide
  · exact row_decode_of_list_query directData 992 (sortPair 16 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 16 56) 2 0 1 3 51
      masks016 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[51]!.signs[8]! = (-1)
    rw [holo_signs_code051]
    decide
  · exact Or.inr rfl

theorem holo_row_code051_index009 :
    HoloNaturalRow directData (51 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 51 9 1599 (sortPair 30 54) (-1)
  · change directData.holoMaps[51]!.pairNumbers[9]! = 1599
    rw [holo_numbers_code051]
    decide
  · exact row_decode_of_list_query directData 1599 (sortPair 30 54) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 30 54) 0 2 3 1 51
      masks030 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[51]!.signs[9]! = (-1)
    rw [holo_signs_code051]
    decide
  · exact Or.inr rfl

theorem holo_row_code051_index010 :
    HoloNaturalRow directData (51 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 51 10 1841 (sortPair 37 65) (-1)
  · change directData.holoMaps[51]!.pairNumbers[10]! = 1841
    rw [holo_numbers_code051]
    decide
  · exact row_decode_of_list_query directData 1841 (sortPair 37 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 37 65) 1 0 2 3 51
      masks037 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[51]!.signs[10]! = (-1)
    rw [holo_signs_code051]
    decide
  · exact Or.inr rfl

theorem holo_row_code051_index011 :
    HoloNaturalRow directData (51 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 51 11 2037 (sortPair 45 57) (-1)
  · change directData.holoMaps[51]!.pairNumbers[11]! = 2037
    rw [holo_numbers_code051]
    decide
  · exact row_decode_of_list_query directData 2037 (sortPair 45 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 45 57) 3 2 0 1 51
      masks045 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[51]!.signs[11]! = (-1)
    rw [holo_signs_code051]
    decide
  · exact Or.inr rfl

theorem holo_row_code051_index012 :
    HoloNaturalRow directData (51 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 51 12 2024 (sortPair 44 66) 1
  · change directData.holoMaps[51]!.pairNumbers[12]! = 2024
    rw [holo_numbers_code051]
    decide
  · exact row_decode_of_list_query directData 2024 (sortPair 44 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 44 66) 3 0 0 3 51
      masks044 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[51]!.signs[12]! = 1
    rw [holo_signs_code051]
    decide
  · exact Or.inl rfl

theorem holo_row_code051_index013 :
    HoloNaturalRow directData (51 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 51 13 2065 (sortPair 46 64) 1
  · change directData.holoMaps[51]!.pairNumbers[13]! = 2065
    rw [holo_numbers_code051]
    decide
  · exact row_decode_of_list_query directData 2065 (sortPair 46 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 46 64) 1 2 2 1 51
      masks046 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[51]!.signs[13]! = 1
    rw [holo_signs_code051]
    decide
  · exact Or.inl rfl

theorem holo_rows_code051 :
    ∀ i : Fin ((holoCoordinates directData).gram 51).dimension,
      HoloRowSound directData (51 : Fin 256) i := by
  apply holo_rows_of_natural directData 51 14 holo_dimension_code051
  intro j
  fin_cases j
  · exact holo_row_code051_index000
  · exact holo_row_code051_index001
  · exact holo_row_code051_index002
  · exact holo_row_code051_index003
  · exact holo_row_code051_index004
  · exact holo_row_code051_index005
  · exact holo_row_code051_index006
  · exact holo_row_code051_index007
  · exact holo_row_code051_index008
  · exact holo_row_code051_index009
  · exact holo_row_code051_index010
  · exact holo_row_code051_index011
  · exact holo_row_code051_index012
  · exact holo_row_code051_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code051_index000 :
    MixedNaturalRow directData (51 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 51 0 55 (0,55) 1
  · change directData.mixedMaps[51]!.pairNumbers[0]! = 55
    rw [mixed_numbers_code051]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (0,55) 0 0 3 3 51
      masks000 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[51]!.signs[0]! = 1
    rw [mixed_signs_code051]
    decide
  · exact Or.inl rfl

theorem mixed_row_code051_index001 :
    MixedNaturalRow directData (51 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 51 1 1588 (23,47) 1
  · change directData.mixedMaps[51]!.pairNumbers[1]! = 1588
    rw [mixed_numbers_code051]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (23,47) 2 2 1 1 51
      masks023 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[51]!.signs[1]! = 1
    rw [mixed_signs_code051]
    decide
  · exact Or.inl rfl

theorem mixed_row_code051_index002 :
    MixedNaturalRow directData (51 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 51 2 1656 (24,48) 1
  · change directData.mixedMaps[51]!.pairNumbers[2]! = 1656
    rw [mixed_numbers_code051]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (24,48) 10 2 9 1 51
      masks024 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[51]!.signs[2]! = 1
    rw [mixed_signs_code051]
    decide
  · exact Or.inl rfl

theorem mixed_row_code051_index003 :
    MixedNaturalRow directData (51 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 51 3 1724 (25,49) 1
  · change directData.mixedMaps[51]!.pairNumbers[3]! = 1724
    rw [mixed_numbers_code051]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (25,49) 10 10 9 9 51
      masks025 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[51]!.signs[3]! = 1
    rw [mixed_signs_code051]
    decide
  · exact Or.inl rfl

theorem mixed_row_code051_index004 :
    MixedNaturalRow directData (51 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 51 4 1792 (26,50) 1
  · change directData.mixedMaps[51]!.pairNumbers[4]! = 1792
    rw [mixed_numbers_code051]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (26,50) 2 10 1 9 51
      masks026 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[51]!.signs[4]! = 1
    rw [mixed_signs_code051]
    decide
  · exact Or.inl rfl

theorem mixed_row_code051_index005 :
    MixedNaturalRow directData (51 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 51 5 1860 (27,51) 1
  · change directData.mixedMaps[51]!.pairNumbers[5]! = 1860
    rw [mixed_numbers_code051]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (27,51) 6 2 5 1 51
      masks027 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[51]!.signs[5]! = 1
    rw [mixed_signs_code051]
    decide
  · exact Or.inl rfl

theorem mixed_row_code051_index006 :
    MixedNaturalRow directData (51 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 51 6 1928 (28,52) 1
  · change directData.mixedMaps[51]!.pairNumbers[6]! = 1928
    rw [mixed_numbers_code051]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (28,52) 6 6 5 5 51
      masks028 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[51]!.signs[6]! = 1
    rw [mixed_signs_code051]
    decide
  · exact Or.inl rfl

theorem mixed_row_code051_index007 :
    MixedNaturalRow directData (51 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 51 7 1996 (29,53) 1
  · change directData.mixedMaps[51]!.pairNumbers[7]! = 1996
    rw [mixed_numbers_code051]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (29,53) 2 6 1 5 51
      masks029 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[51]!.signs[7]! = 1
    rw [mixed_signs_code051]
    decide
  · exact Or.inl rfl

theorem mixed_row_code051_index008 :
    MixedNaturalRow directData (51 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 51 8 1128 (16,56) (-1)
  · change directData.mixedMaps[51]!.pairNumbers[8]! = 1128
    rw [mixed_numbers_code051]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (16,56) 2 0 1 3 51
      masks016 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[51]!.signs[8]! = (-1)
    rw [mixed_signs_code051]
    decide
  · exact Or.inr rfl

theorem mixed_row_code051_index009 :
    MixedNaturalRow directData (51 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 51 9 2064 (30,54) (-1)
  · change directData.mixedMaps[51]!.pairNumbers[9]! = 2064
    rw [mixed_numbers_code051]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (30,54) 0 2 3 1 51
      masks030 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[51]!.signs[9]! = (-1)
    rw [mixed_signs_code051]
    decide
  · exact Or.inr rfl

theorem mixed_row_code051_index010 :
    MixedNaturalRow directData (51 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 51 10 3172 (47,23) 1
  · change directData.mixedMaps[51]!.pairNumbers[10]! = 3172
    rw [mixed_numbers_code051]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (47,23) 1 1 2 2 51
      masks047 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[51]!.signs[10]! = 1
    rw [mixed_signs_code051]
    decide
  · exact Or.inl rfl

theorem mixed_row_code051_index011 :
    MixedNaturalRow directData (51 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 51 11 3240 (48,24) 1
  · change directData.mixedMaps[51]!.pairNumbers[11]! = 3240
    rw [mixed_numbers_code051]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (48,24) 9 1 10 2 51
      masks048 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[51]!.signs[11]! = 1
    rw [mixed_signs_code051]
    decide
  · exact Or.inl rfl

theorem mixed_row_code051_index012 :
    MixedNaturalRow directData (51 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 51 12 3308 (49,25) 1
  · change directData.mixedMaps[51]!.pairNumbers[12]! = 3308
    rw [mixed_numbers_code051]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (49,25) 9 9 10 10 51
      masks049 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[51]!.signs[12]! = 1
    rw [mixed_signs_code051]
    decide
  · exact Or.inl rfl

theorem mixed_row_code051_index013 :
    MixedNaturalRow directData (51 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 51 13 3376 (50,26) 1
  · change directData.mixedMaps[51]!.pairNumbers[13]! = 3376
    rw [mixed_numbers_code051]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (50,26) 1 9 2 10 51
      masks050 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[51]!.signs[13]! = 1
    rw [mixed_signs_code051]
    decide
  · exact Or.inl rfl

theorem mixed_row_code051_index014 :
    MixedNaturalRow directData (51 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 51 14 3444 (51,27) 1
  · change directData.mixedMaps[51]!.pairNumbers[14]! = 3444
    rw [mixed_numbers_code051]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (51,27) 5 1 6 2 51
      masks051 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[51]!.signs[14]! = 1
    rw [mixed_signs_code051]
    decide
  · exact Or.inl rfl

theorem mixed_row_code051_index015 :
    MixedNaturalRow directData (51 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 51 15 3512 (52,28) 1
  · change directData.mixedMaps[51]!.pairNumbers[15]! = 3512
    rw [mixed_numbers_code051]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (52,28) 5 5 6 6 51
      masks052 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[51]!.signs[15]! = 1
    rw [mixed_signs_code051]
    decide
  · exact Or.inl rfl

theorem mixed_row_code051_index016 :
    MixedNaturalRow directData (51 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 51 16 3580 (53,29) 1
  · change directData.mixedMaps[51]!.pairNumbers[16]! = 3580
    rw [mixed_numbers_code051]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (53,29) 1 5 2 6 51
      masks053 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[51]!.signs[16]! = 1
    rw [mixed_signs_code051]
    decide
  · exact Or.inl rfl

theorem mixed_row_code051_index017 :
    MixedNaturalRow directData (51 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 51 17 3685 (55,0) 1
  · change directData.mixedMaps[51]!.pairNumbers[17]! = 3685
    rw [mixed_numbers_code051]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (55,0) 3 3 0 0 51
      masks055 masks000 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[51]!.signs[17]! = 1
    rw [mixed_signs_code051]
    decide
  · exact Or.inl rfl

theorem mixed_row_code051_index018 :
    MixedNaturalRow directData (51 : Fin 256) 18 := by
  apply mixed_natural_row_of_queries directData 51 18 3648 (54,30) (-1)
  · change directData.mixedMaps[51]!.pairNumbers[18]! = 3648
    rw [mixed_numbers_code051]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (54,30) 3 1 0 2 51
      masks054 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[51]!.signs[18]! = (-1)
    rw [mixed_signs_code051]
    decide
  · exact Or.inr rfl

theorem mixed_row_code051_index019 :
    MixedNaturalRow directData (51 : Fin 256) 19 := by
  apply mixed_natural_row_of_queries directData 51 19 3768 (56,16) (-1)
  · change directData.mixedMaps[51]!.pairNumbers[19]! = 3768
    rw [mixed_numbers_code051]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (56,16) 1 3 2 0 51
      masks056 masks016 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[51]!.signs[19]! = (-1)
    rw [mixed_signs_code051]
    decide
  · exact Or.inr rfl

theorem mixed_row_code051_index020 :
    MixedNaturalRow directData (51 : Fin 256) 20 := by
  apply mixed_natural_row_of_queries directData 51 20 2544 (37,65) (-1)
  · change directData.mixedMaps[51]!.pairNumbers[20]! = 2544
    rw [mixed_numbers_code051]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (37,65) 1 0 2 3 51
      masks037 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[51]!.signs[20]! = (-1)
    rw [mixed_signs_code051]
    decide
  · exact Or.inr rfl

theorem mixed_row_code051_index021 :
    MixedNaturalRow directData (51 : Fin 256) 21 := by
  apply mixed_natural_row_of_queries directData 51 21 3072 (45,57) (-1)
  · change directData.mixedMaps[51]!.pairNumbers[21]! = 3072
    rw [mixed_numbers_code051]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (45,57) 3 2 0 1 51
      masks045 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[51]!.signs[21]! = (-1)
    rw [mixed_signs_code051]
    decide
  · exact Or.inr rfl

theorem mixed_row_code051_index022 :
    MixedNaturalRow directData (51 : Fin 256) 22 := by
  apply mixed_natural_row_of_queries directData 51 22 3014 (44,66) 1
  · change directData.mixedMaps[51]!.pairNumbers[22]! = 3014
    rw [mixed_numbers_code051]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (44,66) 3 0 0 3 51
      masks044 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[51]!.signs[22]! = 1
    rw [mixed_signs_code051]
    decide
  · exact Or.inl rfl

theorem mixed_row_code051_index023 :
    MixedNaturalRow directData (51 : Fin 256) 23 := by
  apply mixed_natural_row_of_queries directData 51 23 3146 (46,64) 1
  · change directData.mixedMaps[51]!.pairNumbers[23]! = 3146
    rw [mixed_numbers_code051]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (46,64) 1 2 2 1 51
      masks046 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[51]!.signs[23]! = 1
    rw [mixed_signs_code051]
    decide
  · exact Or.inl rfl

theorem mixed_row_code051_index024 :
    MixedNaturalRow directData (51 : Fin 256) 24 := by
  apply mixed_natural_row_of_queries directData 51 24 3864 (57,45) (-1)
  · change directData.mixedMaps[51]!.pairNumbers[24]! = 3864
    rw [mixed_numbers_code051]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (57,45) 0 1 3 2 51
      masks057 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[51]!.signs[24]! = (-1)
    rw [mixed_signs_code051]
    decide
  · exact Or.inr rfl

theorem mixed_row_code051_index025 :
    MixedNaturalRow directData (51 : Fin 256) 25 := by
  apply mixed_natural_row_of_queries directData 51 25 4392 (65,37) (-1)
  · change directData.mixedMaps[51]!.pairNumbers[25]! = 4392
    rw [mixed_numbers_code051]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (65,37) 2 3 1 0 51
      masks065 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[51]!.signs[25]! = (-1)
    rw [mixed_signs_code051]
    decide
  · exact Or.inr rfl

theorem mixed_row_code051_index026 :
    MixedNaturalRow directData (51 : Fin 256) 26 := by
  apply mixed_natural_row_of_queries directData 51 26 4334 (64,46) 1
  · change directData.mixedMaps[51]!.pairNumbers[26]! = 4334
    rw [mixed_numbers_code051]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (64,46) 2 1 1 2 51
      masks064 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[51]!.signs[26]! = 1
    rw [mixed_signs_code051]
    decide
  · exact Or.inl rfl

theorem mixed_row_code051_index027 :
    MixedNaturalRow directData (51 : Fin 256) 27 := by
  apply mixed_natural_row_of_queries directData 51 27 4466 (66,44) 1
  · change directData.mixedMaps[51]!.pairNumbers[27]! = 4466
    rw [mixed_numbers_code051]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (66,44) 0 3 3 0 51
      masks066 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[51]!.signs[27]! = 1
    rw [mixed_signs_code051]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code051 :
    ∀ i : Fin ((mixedCoordinates directData).gram 51).dimension,
      MixedRowSound directData (51 : Fin 256) i := by
  apply mixed_rows_of_natural directData 51 28 mixed_dimension_code051
  intro j
  fin_cases j
  · exact mixed_row_code051_index000
  · exact mixed_row_code051_index001
  · exact mixed_row_code051_index002
  · exact mixed_row_code051_index003
  · exact mixed_row_code051_index004
  · exact mixed_row_code051_index005
  · exact mixed_row_code051_index006
  · exact mixed_row_code051_index007
  · exact mixed_row_code051_index008
  · exact mixed_row_code051_index009
  · exact mixed_row_code051_index010
  · exact mixed_row_code051_index011
  · exact mixed_row_code051_index012
  · exact mixed_row_code051_index013
  · exact mixed_row_code051_index014
  · exact mixed_row_code051_index015
  · exact mixed_row_code051_index016
  · exact mixed_row_code051_index017
  · exact mixed_row_code051_index018
  · exact mixed_row_code051_index019
  · exact mixed_row_code051_index020
  · exact mixed_row_code051_index021
  · exact mixed_row_code051_index022
  · exact mixed_row_code051_index023
  · exact mixed_row_code051_index024
  · exact mixed_row_code051_index025
  · exact mixed_row_code051_index026
  · exact mixed_row_code051_index027

end PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data
