/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/RowsPart08
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/RowsPart08.holo_row_code200_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes192Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code200_index000 :
    HoloNaturalRow directData (200 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 200 0 14 (sortPair 0 14) 1
  · change directData.holoMaps[200]!.pairNumbers[0]! = 14
    rw [holo_numbers_code200]
    decide
  · exact row_decode_of_list_query directData 14 (sortPair 0 14) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 14) 0 0 8 12 200
      masks000 masks014 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[200]!.signs[0]! = 1
    rw [holo_signs_code200]
    decide
  · exact Or.inl rfl

theorem holo_row_code200_index001 :
    HoloNaturalRow directData (200 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 200 1 143 (sortPair 2 12) 1
  · change directData.holoMaps[200]!.pairNumbers[1]! = 143
    rw [holo_numbers_code200]
    decide
  · exact row_decode_of_list_query directData 143 (sortPair 2 12) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 12) 8 8 0 4 200
      masks002 masks012 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[200]!.signs[1]! = 1
    rw [holo_signs_code200]
    decide
  · exact Or.inl rfl

theorem holo_row_code200_index002 :
    HoloNaturalRow directData (200 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 200 2 1057 (sortPair 18 22) 1
  · change directData.holoMaps[200]!.pairNumbers[2]! = 1057
    rw [holo_numbers_code200]
    decide
  · exact row_decode_of_list_query directData 1057 (sortPair 18 22) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 18 22) 10 8 2 4 200
      masks018 masks022 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[200]!.signs[2]! = 1
    rw [holo_signs_code200]
    decide
  · exact Or.inl rfl

theorem holo_row_code200_index003 :
    HoloNaturalRow directData (200 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 200 3 1379 (sortPair 25 29) 1
  · change directData.holoMaps[200]!.pairNumbers[3]! = 1379
    rw [holo_numbers_code200]
    decide
  · exact row_decode_of_list_query directData 1379 (sortPair 25 29) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 25 29) 10 10 2 6 200
      masks025 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[200]!.signs[3]! = 1
    rw [holo_signs_code200]
    decide
  · exact Or.inl rfl

theorem holo_row_code200_index004 :
    HoloNaturalRow directData (200 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 200 4 1652 (sortPair 32 36) 1
  · change directData.holoMaps[200]!.pairNumbers[4]! = 1652
    rw [holo_numbers_code200]
    decide
  · exact row_decode_of_list_query directData 1652 (sortPair 32 36) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 32 36) 8 10 0 6 200
      masks032 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[200]!.signs[4]! = 1
    rw [holo_signs_code200]
    decide
  · exact Or.inl rfl

theorem holo_row_code200_index005 :
    HoloNaturalRow directData (200 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 200 5 1876 (sortPair 39 43) 1
  · change directData.holoMaps[200]!.pairNumbers[5]! = 1876
    rw [holo_numbers_code200]
    decide
  · exact row_decode_of_list_query directData 1876 (sortPair 39 43) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 39 43) 9 8 1 4 200
      masks039 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[200]!.signs[5]! = 1
    rw [holo_signs_code200]
    decide
  · exact Or.inl rfl

theorem holo_row_code200_index006 :
    HoloNaturalRow directData (200 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 200 6 2111 (sortPair 49 53) 1
  · change directData.holoMaps[200]!.pairNumbers[6]! = 2111
    rw [holo_numbers_code200]
    decide
  · exact row_decode_of_list_query directData 2111 (sortPair 49 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 49 53) 9 9 1 5 200
      masks049 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[200]!.signs[6]! = 1
    rw [holo_signs_code200]
    decide
  · exact Or.inl rfl

theorem holo_row_code200_index007 :
    HoloNaturalRow directData (200 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 200 7 2246 (sortPair 59 63) 1
  · change directData.holoMaps[200]!.pairNumbers[7]! = 2246
    rw [holo_numbers_code200]
    decide
  · exact row_decode_of_list_query directData 2246 (sortPair 59 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 59 63) 8 9 0 5 200
      masks059 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[200]!.signs[7]! = 1
    rw [holo_signs_code200]
    decide
  · exact Or.inl rfl

theorem holo_row_code200_index008 :
    HoloNaturalRow directData (200 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 200 8 81 (sortPair 1 15) (-1)
  · change directData.holoMaps[200]!.pairNumbers[8]! = 81
    rw [holo_numbers_code200]
    decide
  · exact row_decode_of_list_query directData 81 (sortPair 1 15) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 15) 8 0 0 12 200
      masks001 masks015 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[200]!.signs[8]! = (-1)
    rw [holo_signs_code200]
    decide
  · exact Or.inr rfl

theorem holo_row_code200_index009 :
    HoloNaturalRow directData (200 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 200 9 208 (sortPair 3 13) (-1)
  · change directData.holoMaps[200]!.pairNumbers[9]! = 208
    rw [holo_numbers_code200]
    decide
  · exact row_decode_of_list_query directData 208 (sortPair 3 13) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 13) 0 8 8 4 200
      masks003 masks013 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[200]!.signs[9]! = (-1)
    rw [holo_signs_code200]
    decide
  · exact Or.inr rfl

theorem holo_row_code200_index010 :
    HoloNaturalRow directData (200 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 200 10 389 (sortPair 6 8) (-1)
  · change directData.holoMaps[200]!.pairNumbers[10]! = 389
    rw [holo_numbers_code200]
    decide
  · exact row_decode_of_list_query directData 389 (sortPair 6 8) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 8) 12 8 4 4 200
      masks006 masks008 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[200]!.signs[10]! = (-1)
    rw [holo_signs_code200]
    decide
  · exact Or.inr rfl

theorem holo_row_code200_index011 :
    HoloNaturalRow directData (200 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 200 11 268 (sortPair 4 10) (-1)
  · change directData.holoMaps[200]!.pairNumbers[11]! = 268
    rw [holo_numbers_code200]
    decide
  · exact row_decode_of_list_query directData 268 (sortPair 4 10) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 10) 4 0 12 12 200
      masks004 masks010 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[200]!.signs[11]! = (-1)
    rw [holo_signs_code200]
    decide
  · exact Or.inr rfl

theorem holo_row_code200_index012 :
    HoloNaturalRow directData (200 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 200 12 450 (sortPair 7 9) 1
  · change directData.holoMaps[200]!.pairNumbers[12]! = 450
    rw [holo_numbers_code200]
    decide
  · exact row_decode_of_list_query directData 450 (sortPair 7 9) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 9) 4 8 12 4 200
      masks007 masks009 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[200]!.signs[12]! = 1
    rw [holo_signs_code200]
    decide
  · exact Or.inl rfl

theorem holo_row_code200_index013 :
    HoloNaturalRow directData (200 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 200 13 331 (sortPair 5 11) 1
  · change directData.holoMaps[200]!.pairNumbers[13]! = 331
    rw [holo_numbers_code200]
    decide
  · exact row_decode_of_list_query directData 331 (sortPair 5 11) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 11) 12 0 4 12 200
      masks005 masks011 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[200]!.signs[13]! = 1
    rw [holo_signs_code200]
    decide
  · exact Or.inl rfl

theorem holo_rows_code200 :
    ∀ i : Fin ((holoCoordinates directData).gram 200).dimension,
      HoloRowSound directData (200 : Fin 256) i := by
  apply holo_rows_of_natural directData 200 14 holo_dimension_code200
  intro j
  fin_cases j
  · exact holo_row_code200_index000
  · exact holo_row_code200_index001
  · exact holo_row_code200_index002
  · exact holo_row_code200_index003
  · exact holo_row_code200_index004
  · exact holo_row_code200_index005
  · exact holo_row_code200_index006
  · exact holo_row_code200_index007
  · exact holo_row_code200_index008
  · exact holo_row_code200_index009
  · exact holo_row_code200_index010
  · exact holo_row_code200_index011
  · exact holo_row_code200_index012
  · exact holo_row_code200_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code200_index000 :
    MixedNaturalRow directData (200 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 200 0 14 (0,14) 1
  · change directData.mixedMaps[200]!.pairNumbers[0]! = 14
    rw [mixed_numbers_code200]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (0,14) 0 0 8 12 200
      masks000 masks014 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[200]!.signs[0]! = 1
    rw [mixed_signs_code200]
    decide
  · exact Or.inl rfl

theorem mixed_row_code200_index001 :
    MixedNaturalRow directData (200 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 200 1 146 (2,12) 1
  · change directData.mixedMaps[200]!.pairNumbers[1]! = 146
    rw [mixed_numbers_code200]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (2,12) 8 8 0 4 200
      masks002 masks012 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[200]!.signs[1]! = 1
    rw [mixed_signs_code200]
    decide
  · exact Or.inl rfl

theorem mixed_row_code200_index002 :
    MixedNaturalRow directData (200 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 200 2 1228 (18,22) 1
  · change directData.mixedMaps[200]!.pairNumbers[2]! = 1228
    rw [mixed_numbers_code200]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (18,22) 10 8 2 4 200
      masks018 masks022 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[200]!.signs[2]! = 1
    rw [mixed_signs_code200]
    decide
  · exact Or.inl rfl

theorem mixed_row_code200_index003 :
    MixedNaturalRow directData (200 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 200 3 1704 (25,29) 1
  · change directData.mixedMaps[200]!.pairNumbers[3]! = 1704
    rw [mixed_numbers_code200]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (25,29) 10 10 2 6 200
      masks025 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[200]!.signs[3]! = 1
    rw [mixed_signs_code200]
    decide
  · exact Or.inl rfl

theorem mixed_row_code200_index004 :
    MixedNaturalRow directData (200 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 200 4 2180 (32,36) 1
  · change directData.mixedMaps[200]!.pairNumbers[4]! = 2180
    rw [mixed_numbers_code200]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (32,36) 8 10 0 6 200
      masks032 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[200]!.signs[4]! = 1
    rw [mixed_signs_code200]
    decide
  · exact Or.inl rfl

theorem mixed_row_code200_index005 :
    MixedNaturalRow directData (200 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 200 5 2656 (39,43) 1
  · change directData.mixedMaps[200]!.pairNumbers[5]! = 2656
    rw [mixed_numbers_code200]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (39,43) 9 8 1 4 200
      masks039 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[200]!.signs[5]! = 1
    rw [mixed_signs_code200]
    decide
  · exact Or.inl rfl

theorem mixed_row_code200_index006 :
    MixedNaturalRow directData (200 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 200 6 3336 (49,53) 1
  · change directData.mixedMaps[200]!.pairNumbers[6]! = 3336
    rw [mixed_numbers_code200]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (49,53) 9 9 1 5 200
      masks049 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[200]!.signs[6]! = 1
    rw [mixed_signs_code200]
    decide
  · exact Or.inl rfl

theorem mixed_row_code200_index007 :
    MixedNaturalRow directData (200 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 200 7 4016 (59,63) 1
  · change directData.mixedMaps[200]!.pairNumbers[7]! = 4016
    rw [mixed_numbers_code200]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (59,63) 8 9 0 5 200
      masks059 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[200]!.signs[7]! = 1
    rw [mixed_signs_code200]
    decide
  · exact Or.inl rfl

theorem mixed_row_code200_index008 :
    MixedNaturalRow directData (200 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 200 8 82 (1,15) (-1)
  · change directData.mixedMaps[200]!.pairNumbers[8]! = 82
    rw [mixed_numbers_code200]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (1,15) 8 0 0 12 200
      masks001 masks015 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[200]!.signs[8]! = (-1)
    rw [mixed_signs_code200]
    decide
  · exact Or.inr rfl

theorem mixed_row_code200_index009 :
    MixedNaturalRow directData (200 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 200 9 214 (3,13) (-1)
  · change directData.mixedMaps[200]!.pairNumbers[9]! = 214
    rw [mixed_numbers_code200]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (3,13) 0 8 8 4 200
      masks003 masks013 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[200]!.signs[9]! = (-1)
    rw [mixed_signs_code200]
    decide
  · exact Or.inr rfl

theorem mixed_row_code200_index010 :
    MixedNaturalRow directData (200 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 200 10 806 (12,2) 1
  · change directData.mixedMaps[200]!.pairNumbers[10]! = 806
    rw [mixed_numbers_code200]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (12,2) 0 4 8 8 200
      masks012 masks002 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[200]!.signs[10]! = 1
    rw [mixed_signs_code200]
    decide
  · exact Or.inl rfl

theorem mixed_row_code200_index011 :
    MixedNaturalRow directData (200 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 200 11 1492 (22,18) 1
  · change directData.mixedMaps[200]!.pairNumbers[11]! = 1492
    rw [mixed_numbers_code200]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (22,18) 2 4 10 8 200
      masks022 masks018 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[200]!.signs[11]! = 1
    rw [mixed_signs_code200]
    decide
  · exact Or.inl rfl

theorem mixed_row_code200_index012 :
    MixedNaturalRow directData (200 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 200 12 1968 (29,25) 1
  · change directData.mixedMaps[200]!.pairNumbers[12]! = 1968
    rw [mixed_numbers_code200]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (29,25) 2 6 10 10 200
      masks029 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[200]!.signs[12]! = 1
    rw [mixed_signs_code200]
    decide
  · exact Or.inl rfl

theorem mixed_row_code200_index013 :
    MixedNaturalRow directData (200 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 200 13 2444 (36,32) 1
  · change directData.mixedMaps[200]!.pairNumbers[13]! = 2444
    rw [mixed_numbers_code200]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (36,32) 0 6 8 10 200
      masks036 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[200]!.signs[13]! = 1
    rw [mixed_signs_code200]
    decide
  · exact Or.inl rfl

theorem mixed_row_code200_index014 :
    MixedNaturalRow directData (200 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 200 14 2920 (43,39) 1
  · change directData.mixedMaps[200]!.pairNumbers[14]! = 2920
    rw [mixed_numbers_code200]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (43,39) 1 4 9 8 200
      masks043 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[200]!.signs[14]! = 1
    rw [mixed_signs_code200]
    decide
  · exact Or.inl rfl

theorem mixed_row_code200_index015 :
    MixedNaturalRow directData (200 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 200 15 3600 (53,49) 1
  · change directData.mixedMaps[200]!.pairNumbers[15]! = 3600
    rw [mixed_numbers_code200]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (53,49) 1 5 9 9 200
      masks053 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[200]!.signs[15]! = 1
    rw [mixed_signs_code200]
    decide
  · exact Or.inl rfl

theorem mixed_row_code200_index016 :
    MixedNaturalRow directData (200 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 200 16 4280 (63,59) 1
  · change directData.mixedMaps[200]!.pairNumbers[16]! = 4280
    rw [mixed_numbers_code200]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (63,59) 0 5 8 9 200
      masks063 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[200]!.signs[16]! = 1
    rw [mixed_signs_code200]
    decide
  · exact Or.inl rfl

theorem mixed_row_code200_index017 :
    MixedNaturalRow directData (200 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 200 17 938 (14,0) 1
  · change directData.mixedMaps[200]!.pairNumbers[17]! = 938
    rw [mixed_numbers_code200]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (14,0) 8 12 0 0 200
      masks014 masks000 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[200]!.signs[17]! = 1
    rw [mixed_signs_code200]
    decide
  · exact Or.inl rfl

theorem mixed_row_code200_index018 :
    MixedNaturalRow directData (200 : Fin 256) 18 := by
  apply mixed_natural_row_of_queries directData 200 18 874 (13,3) (-1)
  · change directData.mixedMaps[200]!.pairNumbers[18]! = 874
    rw [mixed_numbers_code200]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (13,3) 8 4 0 8 200
      masks013 masks003 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[200]!.signs[18]! = (-1)
    rw [mixed_signs_code200]
    decide
  · exact Or.inr rfl

theorem mixed_row_code200_index019 :
    MixedNaturalRow directData (200 : Fin 256) 19 := by
  apply mixed_natural_row_of_queries directData 200 19 1006 (15,1) (-1)
  · change directData.mixedMaps[200]!.pairNumbers[19]! = 1006
    rw [mixed_numbers_code200]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (15,1) 0 12 8 0 200
      masks015 masks001 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[200]!.signs[19]! = (-1)
    rw [mixed_signs_code200]
    decide
  · exact Or.inr rfl

theorem mixed_row_code200_index020 :
    MixedNaturalRow directData (200 : Fin 256) 20 := by
  apply mixed_natural_row_of_queries directData 200 20 542 (8,6) (-1)
  · change directData.mixedMaps[200]!.pairNumbers[20]! = 542
    rw [mixed_numbers_code200]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (8,6) 4 4 12 8 200
      masks008 masks006 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[200]!.signs[20]! = (-1)
    rw [mixed_signs_code200]
    decide
  · exact Or.inr rfl

theorem mixed_row_code200_index021 :
    MixedNaturalRow directData (200 : Fin 256) 21 := by
  apply mixed_natural_row_of_queries directData 200 21 674 (10,4) (-1)
  · change directData.mixedMaps[200]!.pairNumbers[21]! = 674
    rw [mixed_numbers_code200]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (10,4) 12 12 4 0 200
      masks010 masks004 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[200]!.signs[21]! = (-1)
    rw [mixed_signs_code200]
    decide
  · exact Or.inr rfl

theorem mixed_row_code200_index022 :
    MixedNaturalRow directData (200 : Fin 256) 22 := by
  apply mixed_natural_row_of_queries directData 200 22 610 (9,7) 1
  · change directData.mixedMaps[200]!.pairNumbers[22]! = 610
    rw [mixed_numbers_code200]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (9,7) 12 4 4 8 200
      masks009 masks007 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[200]!.signs[22]! = 1
    rw [mixed_signs_code200]
    decide
  · exact Or.inl rfl

theorem mixed_row_code200_index023 :
    MixedNaturalRow directData (200 : Fin 256) 23 := by
  apply mixed_natural_row_of_queries directData 200 23 742 (11,5) 1
  · change directData.mixedMaps[200]!.pairNumbers[23]! = 742
    rw [mixed_numbers_code200]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (11,5) 4 12 12 0 200
      masks011 masks005 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[200]!.signs[23]! = 1
    rw [mixed_signs_code200]
    decide
  · exact Or.inl rfl

theorem mixed_row_code200_index024 :
    MixedNaturalRow directData (200 : Fin 256) 24 := by
  apply mixed_natural_row_of_queries directData 200 24 278 (4,10) (-1)
  · change directData.mixedMaps[200]!.pairNumbers[24]! = 278
    rw [mixed_numbers_code200]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (4,10) 4 0 12 12 200
      masks004 masks010 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[200]!.signs[24]! = (-1)
    rw [mixed_signs_code200]
    decide
  · exact Or.inr rfl

theorem mixed_row_code200_index025 :
    MixedNaturalRow directData (200 : Fin 256) 25 := by
  apply mixed_natural_row_of_queries directData 200 25 410 (6,8) (-1)
  · change directData.mixedMaps[200]!.pairNumbers[25]! = 410
    rw [mixed_numbers_code200]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (6,8) 12 8 4 4 200
      masks006 masks008 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[200]!.signs[25]! = (-1)
    rw [mixed_signs_code200]
    decide
  · exact Or.inr rfl

theorem mixed_row_code200_index026 :
    MixedNaturalRow directData (200 : Fin 256) 26 := by
  apply mixed_natural_row_of_queries directData 200 26 346 (5,11) 1
  · change directData.mixedMaps[200]!.pairNumbers[26]! = 346
    rw [mixed_numbers_code200]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (5,11) 12 0 4 12 200
      masks005 masks011 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[200]!.signs[26]! = 1
    rw [mixed_signs_code200]
    decide
  · exact Or.inl rfl

theorem mixed_row_code200_index027 :
    MixedNaturalRow directData (200 : Fin 256) 27 := by
  apply mixed_natural_row_of_queries directData 200 27 478 (7,9) 1
  · change directData.mixedMaps[200]!.pairNumbers[27]! = 478
    rw [mixed_numbers_code200]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (7,9) 4 8 12 4 200
      masks007 masks009 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[200]!.signs[27]! = 1
    rw [mixed_signs_code200]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code200 :
    ∀ i : Fin ((mixedCoordinates directData).gram 200).dimension,
      MixedRowSound directData (200 : Fin 256) i := by
  apply mixed_rows_of_natural directData 200 28 mixed_dimension_code200
  intro j
  fin_cases j
  · exact mixed_row_code200_index000
  · exact mixed_row_code200_index001
  · exact mixed_row_code200_index002
  · exact mixed_row_code200_index003
  · exact mixed_row_code200_index004
  · exact mixed_row_code200_index005
  · exact mixed_row_code200_index006
  · exact mixed_row_code200_index007
  · exact mixed_row_code200_index008
  · exact mixed_row_code200_index009
  · exact mixed_row_code200_index010
  · exact mixed_row_code200_index011
  · exact mixed_row_code200_index012
  · exact mixed_row_code200_index013
  · exact mixed_row_code200_index014
  · exact mixed_row_code200_index015
  · exact mixed_row_code200_index016
  · exact mixed_row_code200_index017
  · exact mixed_row_code200_index018
  · exact mixed_row_code200_index019
  · exact mixed_row_code200_index020
  · exact mixed_row_code200_index021
  · exact mixed_row_code200_index022
  · exact mixed_row_code200_index023
  · exact mixed_row_code200_index024
  · exact mixed_row_code200_index025
  · exact mixed_row_code200_index026
  · exact mixed_row_code200_index027

end PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data
