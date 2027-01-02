/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/RowsPart14
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/RowsPart14.holo_row_code238_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes224Data.FactsPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code238_index000 :
    HoloNaturalRow directData (238 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 238 0 159 (sortPair 2 28) 1
  · change directData.holoMaps[238]!.pairNumbers[0]! = 159
    rw [holo_numbers_code238]
    decide
  · exact row_decode_of_list_query directData 159 (sortPair 2 28) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 28) 8 8 6 6 238
      masks002 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[238]!.signs[0]! = 1
    rw [holo_signs_code238]
    decide
  · exact Or.inl rfl

theorem holo_row_code238_index001 :
    HoloNaturalRow directData (238 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 238 1 525 (sortPair 8 25) 1
  · change directData.holoMaps[238]!.pairNumbers[1]! = 525
    rw [holo_numbers_code238]
    decide
  · exact row_decode_of_list_query directData 525 (sortPair 8 25) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 8 25) 4 4 10 10 238
      masks008 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[238]!.signs[1]! = 1
    rw [holo_signs_code238]
    decide
  · exact Or.inl rfl

theorem holo_row_code238_index002 :
    HoloNaturalRow directData (238 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 238 2 638 (sortPair 10 23) 1
  · change directData.holoMaps[238]!.pairNumbers[2]! = 638
    rw [holo_numbers_code238]
    decide
  · exact row_decode_of_list_query directData 638 (sortPair 10 23) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 23) 12 12 2 2 238
      masks010 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[238]!.signs[2]! = 1
    rw [holo_signs_code238]
    decide
  · exact Or.inl rfl

theorem holo_row_code238_index003 :
    HoloNaturalRow directData (238 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 238 3 584 (sortPair 9 26) (-1)
  · change directData.holoMaps[238]!.pairNumbers[3]! = 584
    rw [holo_numbers_code238]
    decide
  · exact row_decode_of_list_query directData 584 (sortPair 9 26) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 9 26) 12 4 2 10 238
      masks009 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[238]!.signs[3]! = (-1)
    rw [holo_signs_code238]
    decide
  · exact Or.inr rfl

theorem holo_row_code238_index004 :
    HoloNaturalRow directData (238 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 238 4 695 (sortPair 11 24) (-1)
  · change directData.holoMaps[238]!.pairNumbers[4]! = 695
    rw [holo_numbers_code238]
    decide
  · exact row_decode_of_list_query directData 695 (sortPair 11 24) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 24) 4 12 10 2 238
      masks011 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[238]!.signs[4]! = (-1)
    rw [holo_signs_code238]
    decide
  · exact Or.inr rfl

theorem holo_row_code238_index005 :
    HoloNaturalRow directData (238 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 238 5 410 (sortPair 6 29) (-1)
  · change directData.holoMaps[238]!.pairNumbers[5]! = 410
    rw [holo_numbers_code238]
    decide
  · exact row_decode_of_list_query directData 410 (sortPair 6 29) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 29) 12 8 2 6 238
      masks006 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[238]!.signs[5]! = (-1)
    rw [holo_signs_code238]
    decide
  · exact Or.inr rfl

theorem holo_row_code238_index006 :
    HoloNaturalRow directData (238 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 238 6 860 (sortPair 14 27) (-1)
  · change directData.holoMaps[238]!.pairNumbers[6]! = 860
    rw [holo_numbers_code238]
    decide
  · exact row_decode_of_list_query directData 860 (sortPair 14 27) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 27) 8 12 6 2 238
      masks014 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[238]!.signs[6]! = (-1)
    rw [holo_signs_code238]
    decide
  · exact Or.inr rfl

theorem holo_row_code238_index007 :
    HoloNaturalRow directData (238 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 238 7 1070 (sortPair 18 35) (-1)
  · change directData.holoMaps[238]!.pairNumbers[7]! = 1070
    rw [holo_numbers_code238]
    decide
  · exact row_decode_of_list_query directData 1070 (sortPair 18 35) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 18 35) 10 8 4 6 238
      masks018 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[238]!.signs[7]! = (-1)
    rw [holo_signs_code238]
    decide
  · exact Or.inr rfl

theorem holo_row_code238_index008 :
    HoloNaturalRow directData (238 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 238 8 1208 (sortPair 21 32) (-1)
  · change directData.holoMaps[238]!.pairNumbers[8]! = 1208
    rw [holo_numbers_code238]
    decide
  · exact row_decode_of_list_query directData 1208 (sortPair 21 32) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 21 32) 6 4 8 10 238
      masks021 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[238]!.signs[8]! = (-1)
    rw [holo_signs_code238]
    decide
  · exact Or.inr rfl

theorem holo_rows_code238 :
    ∀ i : Fin ((holoCoordinates directData).gram 238).dimension,
      HoloRowSound directData (238 : Fin 256) i := by
  apply holo_rows_of_natural directData 238 9 holo_dimension_code238
  intro j
  fin_cases j
  · exact holo_row_code238_index000
  · exact holo_row_code238_index001
  · exact holo_row_code238_index002
  · exact holo_row_code238_index003
  · exact holo_row_code238_index004
  · exact holo_row_code238_index005
  · exact holo_row_code238_index006
  · exact holo_row_code238_index007
  · exact holo_row_code238_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code238_index000 :
    MixedNaturalRow directData (238 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 238 0 162 (2,28) 1
  · change directData.mixedMaps[238]!.pairNumbers[0]! = 162
    rw [mixed_numbers_code238]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (2,28) 8 8 6 6 238
      masks002 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[238]!.signs[0]! = 1
    rw [mixed_signs_code238]
    decide
  · exact Or.inl rfl

theorem mixed_row_code238_index001 :
    MixedNaturalRow directData (238 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 238 1 561 (8,25) 1
  · change directData.mixedMaps[238]!.pairNumbers[1]! = 561
    rw [mixed_numbers_code238]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (8,25) 4 4 10 10 238
      masks008 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[238]!.signs[1]! = 1
    rw [mixed_signs_code238]
    decide
  · exact Or.inl rfl

theorem mixed_row_code238_index002 :
    MixedNaturalRow directData (238 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 238 2 693 (10,23) 1
  · change directData.mixedMaps[238]!.pairNumbers[2]! = 693
    rw [mixed_numbers_code238]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (10,23) 12 12 2 2 238
      masks010 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[238]!.signs[2]! = 1
    rw [mixed_signs_code238]
    decide
  · exact Or.inl rfl

theorem mixed_row_code238_index003 :
    MixedNaturalRow directData (238 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 238 3 629 (9,26) (-1)
  · change directData.mixedMaps[238]!.pairNumbers[3]! = 629
    rw [mixed_numbers_code238]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (9,26) 12 4 2 10 238
      masks009 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[238]!.signs[3]! = (-1)
    rw [mixed_signs_code238]
    decide
  · exact Or.inr rfl

theorem mixed_row_code238_index004 :
    MixedNaturalRow directData (238 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 238 4 761 (11,24) (-1)
  · change directData.mixedMaps[238]!.pairNumbers[4]! = 761
    rw [mixed_numbers_code238]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (11,24) 4 12 10 2 238
      masks011 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[238]!.signs[4]! = (-1)
    rw [mixed_signs_code238]
    decide
  · exact Or.inr rfl

theorem mixed_row_code238_index005 :
    MixedNaturalRow directData (238 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 238 5 431 (6,29) (-1)
  · change directData.mixedMaps[238]!.pairNumbers[5]! = 431
    rw [mixed_numbers_code238]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (6,29) 12 8 2 6 238
      masks006 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[238]!.signs[5]! = (-1)
    rw [mixed_signs_code238]
    decide
  · exact Or.inr rfl

theorem mixed_row_code238_index006 :
    MixedNaturalRow directData (238 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 238 6 965 (14,27) (-1)
  · change directData.mixedMaps[238]!.pairNumbers[6]! = 965
    rw [mixed_numbers_code238]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (14,27) 8 12 6 2 238
      masks014 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[238]!.signs[6]! = (-1)
    rw [mixed_signs_code238]
    decide
  · exact Or.inr rfl

theorem mixed_row_code238_index007 :
    MixedNaturalRow directData (238 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 238 7 1551 (23,10) 1
  · change directData.mixedMaps[238]!.pairNumbers[7]! = 1551
    rw [mixed_numbers_code238]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (23,10) 2 2 12 12 238
      masks023 masks010 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[238]!.signs[7]! = 1
    rw [mixed_signs_code238]
    decide
  · exact Or.inl rfl

theorem mixed_row_code238_index008 :
    MixedNaturalRow directData (238 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 238 8 1683 (25,8) 1
  · change directData.mixedMaps[238]!.pairNumbers[8]! = 1683
    rw [mixed_numbers_code238]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (25,8) 10 10 4 4 238
      masks025 masks008 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[238]!.signs[8]! = 1
    rw [mixed_signs_code238]
    decide
  · exact Or.inl rfl

theorem mixed_row_code238_index009 :
    MixedNaturalRow directData (238 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 238 9 1619 (24,11) (-1)
  · change directData.mixedMaps[238]!.pairNumbers[9]! = 1619
    rw [mixed_numbers_code238]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (24,11) 10 2 4 12 238
      masks024 masks011 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[238]!.signs[9]! = (-1)
    rw [mixed_signs_code238]
    decide
  · exact Or.inr rfl

theorem mixed_row_code238_index010 :
    MixedNaturalRow directData (238 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 238 10 1751 (26,9) (-1)
  · change directData.mixedMaps[238]!.pairNumbers[10]! = 1751
    rw [mixed_numbers_code238]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (26,9) 2 10 12 4 238
      masks026 masks009 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[238]!.signs[10]! = (-1)
    rw [mixed_signs_code238]
    decide
  · exact Or.inr rfl

theorem mixed_row_code238_index011 :
    MixedNaturalRow directData (238 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 238 11 1878 (28,2) 1
  · change directData.mixedMaps[238]!.pairNumbers[11]! = 1878
    rw [mixed_numbers_code238]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (28,2) 6 6 8 8 238
      masks028 masks002 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[238]!.signs[11]! = 1
    rw [mixed_signs_code238]
    decide
  · exact Or.inl rfl

theorem mixed_row_code238_index012 :
    MixedNaturalRow directData (238 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 238 12 1823 (27,14) (-1)
  · change directData.mixedMaps[238]!.pairNumbers[12]! = 1823
    rw [mixed_numbers_code238]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (27,14) 6 2 8 12 238
      masks027 masks014 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[238]!.signs[12]! = (-1)
    rw [mixed_signs_code238]
    decide
  · exact Or.inr rfl

theorem mixed_row_code238_index013 :
    MixedNaturalRow directData (238 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 238 13 1949 (29,6) (-1)
  · change directData.mixedMaps[238]!.pairNumbers[13]! = 1949
    rw [mixed_numbers_code238]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (29,6) 2 6 12 8 238
      masks029 masks006 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[238]!.signs[13]! = (-1)
    rw [mixed_signs_code238]
    decide
  · exact Or.inr rfl

theorem mixed_row_code238_index014 :
    MixedNaturalRow directData (238 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 238 14 1241 (18,35) (-1)
  · change directData.mixedMaps[238]!.pairNumbers[14]! = 1241
    rw [mixed_numbers_code238]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (18,35) 10 8 4 6 238
      masks018 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[238]!.signs[14]! = (-1)
    rw [mixed_signs_code238]
    decide
  · exact Or.inr rfl

theorem mixed_row_code238_index015 :
    MixedNaturalRow directData (238 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 238 15 1439 (21,32) (-1)
  · change directData.mixedMaps[238]!.pairNumbers[15]! = 1439
    rw [mixed_numbers_code238]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (21,32) 6 4 8 10 238
      masks021 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[238]!.signs[15]! = (-1)
    rw [mixed_signs_code238]
    decide
  · exact Or.inr rfl

theorem mixed_row_code238_index016 :
    MixedNaturalRow directData (238 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 238 16 2165 (32,21) (-1)
  · change directData.mixedMaps[238]!.pairNumbers[16]! = 2165
    rw [mixed_numbers_code238]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (32,21) 8 10 6 4 238
      masks032 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[238]!.signs[16]! = (-1)
    rw [mixed_signs_code238]
    decide
  · exact Or.inr rfl

theorem mixed_row_code238_index017 :
    MixedNaturalRow directData (238 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 238 17 2363 (35,18) (-1)
  · change directData.mixedMaps[238]!.pairNumbers[17]! = 2363
    rw [mixed_numbers_code238]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (35,18) 4 6 10 8 238
      masks035 masks018 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[238]!.signs[17]! = (-1)
    rw [mixed_signs_code238]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code238 :
    ∀ i : Fin ((mixedCoordinates directData).gram 238).dimension,
      MixedRowSound directData (238 : Fin 256) i := by
  apply mixed_rows_of_natural directData 238 18 mixed_dimension_code238
  intro j
  fin_cases j
  · exact mixed_row_code238_index000
  · exact mixed_row_code238_index001
  · exact mixed_row_code238_index002
  · exact mixed_row_code238_index003
  · exact mixed_row_code238_index004
  · exact mixed_row_code238_index005
  · exact mixed_row_code238_index006
  · exact mixed_row_code238_index007
  · exact mixed_row_code238_index008
  · exact mixed_row_code238_index009
  · exact mixed_row_code238_index010
  · exact mixed_row_code238_index011
  · exact mixed_row_code238_index012
  · exact mixed_row_code238_index013
  · exact mixed_row_code238_index014
  · exact mixed_row_code238_index015
  · exact mixed_row_code238_index016
  · exact mixed_row_code238_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data
