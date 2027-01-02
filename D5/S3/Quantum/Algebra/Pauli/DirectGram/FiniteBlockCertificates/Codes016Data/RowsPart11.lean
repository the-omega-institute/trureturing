/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/RowsPart11
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/RowsPart11.holo_row_code029_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes016Data.FactsPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code029_index000 :
    HoloNaturalRow directData (29 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 29 0 117 (sortPair 1 51) 1
  · change directData.holoMaps[29]!.pairNumbers[0]! = 117
    rw [holo_numbers_code029]
    decide
  · exact row_decode_of_list_query directData 117 (sortPair 1 51) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 51) 8 0 5 1 29
      masks001 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[29]!.signs[0]! = 1
    rw [holo_signs_code029]
    decide
  · exact Or.inl rfl

theorem holo_row_code029_index001 :
    HoloNaturalRow directData (29 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 29 1 306 (sortPair 4 48) 1
  · change directData.holoMaps[29]!.pairNumbers[1]! = 306
    rw [holo_numbers_code029]
    decide
  · exact row_decode_of_list_query directData 306 (sortPair 4 48) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 48) 4 0 9 1 29
      masks004 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[29]!.signs[1]! = 1
    rw [holo_signs_code029]
    decide
  · exact Or.inl rfl

theorem holo_row_code029_index002 :
    HoloNaturalRow directData (29 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 29 2 367 (sortPair 5 47) 1
  · change directData.holoMaps[29]!.pairNumbers[2]! = 367
    rw [holo_numbers_code029]
    decide
  · exact row_decode_of_list_query directData 367 (sortPair 5 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 47) 12 0 1 1 29
      masks005 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[29]!.signs[2]! = 1
    rw [holo_signs_code029]
    decide
  · exact Or.inl rfl

theorem holo_row_code029_index003 :
    HoloNaturalRow directData (29 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 29 3 431 (sortPair 6 50) 1
  · change directData.holoMaps[29]!.pairNumbers[3]! = 431
    rw [holo_numbers_code029]
    decide
  · exact row_decode_of_list_query directData 431 (sortPair 6 50) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 50) 12 8 1 9 29
      masks006 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[29]!.signs[3]! = 1
    rw [holo_signs_code029]
    decide
  · exact Or.inl rfl

theorem holo_row_code029_index004 :
    HoloNaturalRow directData (29 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 29 4 490 (sortPair 7 49) 1
  · change directData.holoMaps[29]!.pairNumbers[4]! = 490
    rw [holo_numbers_code029]
    decide
  · exact row_decode_of_list_query directData 490 (sortPair 7 49) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 49) 4 8 9 9 29
      masks007 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[29]!.signs[4]! = 1
    rw [holo_signs_code029]
    decide
  · exact Or.inl rfl

theorem holo_row_code029_index005 :
    HoloNaturalRow directData (29 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 29 5 611 (sortPair 9 53) 1
  · change directData.holoMaps[29]!.pairNumbers[5]! = 611
    rw [holo_numbers_code029]
    decide
  · exact row_decode_of_list_query directData 611 (sortPair 9 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 9 53) 12 4 1 5 29
      masks009 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[29]!.signs[5]! = 1
    rw [holo_signs_code029]
    decide
  · exact Or.inl rfl

theorem holo_row_code029_index006 :
    HoloNaturalRow directData (29 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 29 6 832 (sortPair 13 52) 1
  · change directData.holoMaps[29]!.pairNumbers[6]! = 832
    rw [holo_numbers_code029]
    decide
  · exact row_decode_of_list_query directData 832 (sortPair 13 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 13 52) 8 4 5 5 29
      masks013 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[29]!.signs[6]! = 1
    rw [holo_signs_code029]
    decide
  · exact Or.inl rfl

theorem holo_row_code029_index007 :
    HoloNaturalRow directData (29 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 29 7 1866 (sortPair 38 61) (-1)
  · change directData.holoMaps[29]!.pairNumbers[7]! = 1866
    rw [holo_numbers_code029]
    decide
  · exact row_decode_of_list_query directData 1866 (sortPair 38 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 38 61) 9 0 4 1 29
      masks038 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[29]!.signs[7]! = (-1)
    rw [holo_signs_code029]
    decide
  · exact Or.inr rfl

theorem holo_row_code029_index008 :
    HoloNaturalRow directData (29 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 29 8 1944 (sortPair 41 58) (-1)
  · change directData.holoMaps[29]!.pairNumbers[8]! = 1944
    rw [holo_numbers_code029]
    decide
  · exact row_decode_of_list_query directData 1944 (sortPair 41 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 41 58) 5 0 8 1 29
      masks041 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[29]!.signs[8]! = (-1)
    rw [holo_signs_code029]
    decide
  · exact Or.inr rfl

theorem holo_rows_code029 :
    ∀ i : Fin ((holoCoordinates directData).gram 29).dimension,
      HoloRowSound directData (29 : Fin 256) i := by
  apply holo_rows_of_natural directData 29 9 holo_dimension_code029
  intro j
  fin_cases j
  · exact holo_row_code029_index000
  · exact holo_row_code029_index001
  · exact holo_row_code029_index002
  · exact holo_row_code029_index003
  · exact holo_row_code029_index004
  · exact holo_row_code029_index005
  · exact holo_row_code029_index006
  · exact holo_row_code029_index007
  · exact holo_row_code029_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code029_index000 :
    MixedNaturalRow directData (29 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 29 0 118 (1,51) 1
  · change directData.mixedMaps[29]!.pairNumbers[0]! = 118
    rw [mixed_numbers_code029]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (1,51) 8 0 5 1 29
      masks001 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[29]!.signs[0]! = 1
    rw [mixed_signs_code029]
    decide
  · exact Or.inl rfl

theorem mixed_row_code029_index001 :
    MixedNaturalRow directData (29 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 29 1 316 (4,48) 1
  · change directData.mixedMaps[29]!.pairNumbers[1]! = 316
    rw [mixed_numbers_code029]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (4,48) 4 0 9 1 29
      masks004 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[29]!.signs[1]! = 1
    rw [mixed_signs_code029]
    decide
  · exact Or.inl rfl

theorem mixed_row_code029_index002 :
    MixedNaturalRow directData (29 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 29 2 382 (5,47) 1
  · change directData.mixedMaps[29]!.pairNumbers[2]! = 382
    rw [mixed_numbers_code029]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (5,47) 12 0 1 1 29
      masks005 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[29]!.signs[2]! = 1
    rw [mixed_signs_code029]
    decide
  · exact Or.inl rfl

theorem mixed_row_code029_index003 :
    MixedNaturalRow directData (29 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 29 3 452 (6,50) 1
  · change directData.mixedMaps[29]!.pairNumbers[3]! = 452
    rw [mixed_numbers_code029]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (6,50) 12 8 1 9 29
      masks006 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[29]!.signs[3]! = 1
    rw [mixed_signs_code029]
    decide
  · exact Or.inl rfl

theorem mixed_row_code029_index004 :
    MixedNaturalRow directData (29 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 29 4 518 (7,49) 1
  · change directData.mixedMaps[29]!.pairNumbers[4]! = 518
    rw [mixed_numbers_code029]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (7,49) 4 8 9 9 29
      masks007 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[29]!.signs[4]! = 1
    rw [mixed_signs_code029]
    decide
  · exact Or.inl rfl

theorem mixed_row_code029_index005 :
    MixedNaturalRow directData (29 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 29 5 656 (9,53) 1
  · change directData.mixedMaps[29]!.pairNumbers[5]! = 656
    rw [mixed_numbers_code029]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (9,53) 12 4 1 5 29
      masks009 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[29]!.signs[5]! = 1
    rw [mixed_signs_code029]
    decide
  · exact Or.inl rfl

theorem mixed_row_code029_index006 :
    MixedNaturalRow directData (29 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 29 6 923 (13,52) 1
  · change directData.mixedMaps[29]!.pairNumbers[6]! = 923
    rw [mixed_numbers_code029]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (13,52) 8 4 5 5 29
      masks013 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[29]!.signs[6]! = 1
    rw [mixed_signs_code029]
    decide
  · exact Or.inl rfl

theorem mixed_row_code029_index007 :
    MixedNaturalRow directData (29 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 29 7 3154 (47,5) 1
  · change directData.mixedMaps[29]!.pairNumbers[7]! = 3154
    rw [mixed_numbers_code029]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (47,5) 1 1 12 0 29
      masks047 masks005 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[29]!.signs[7]! = 1
    rw [mixed_signs_code029]
    decide
  · exact Or.inl rfl

theorem mixed_row_code029_index008 :
    MixedNaturalRow directData (29 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 29 8 3220 (48,4) 1
  · change directData.mixedMaps[29]!.pairNumbers[8]! = 3220
    rw [mixed_numbers_code029]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (48,4) 9 1 4 0 29
      masks048 masks004 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[29]!.signs[8]! = 1
    rw [mixed_signs_code029]
    decide
  · exact Or.inl rfl

theorem mixed_row_code029_index009 :
    MixedNaturalRow directData (29 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 29 9 3290 (49,7) 1
  · change directData.mixedMaps[29]!.pairNumbers[9]! = 3290
    rw [mixed_numbers_code029]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (49,7) 9 9 4 8 29
      masks049 masks007 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[29]!.signs[9]! = 1
    rw [mixed_signs_code029]
    decide
  · exact Or.inl rfl

theorem mixed_row_code029_index010 :
    MixedNaturalRow directData (29 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 29 10 3356 (50,6) 1
  · change directData.mixedMaps[29]!.pairNumbers[10]! = 3356
    rw [mixed_numbers_code029]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (50,6) 1 9 12 8 29
      masks050 masks006 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[29]!.signs[10]! = 1
    rw [mixed_signs_code029]
    decide
  · exact Or.inl rfl

theorem mixed_row_code029_index011 :
    MixedNaturalRow directData (29 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 29 11 3418 (51,1) 1
  · change directData.mixedMaps[29]!.pairNumbers[11]! = 3418
    rw [mixed_numbers_code029]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (51,1) 5 1 8 0 29
      masks051 masks001 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[29]!.signs[11]! = 1
    rw [mixed_signs_code029]
    decide
  · exact Or.inl rfl

theorem mixed_row_code029_index012 :
    MixedNaturalRow directData (29 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 29 12 3497 (52,13) 1
  · change directData.mixedMaps[29]!.pairNumbers[12]! = 3497
    rw [mixed_numbers_code029]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (52,13) 5 5 8 4 29
      masks052 masks013 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[29]!.signs[12]! = 1
    rw [mixed_signs_code029]
    decide
  · exact Or.inl rfl

theorem mixed_row_code029_index013 :
    MixedNaturalRow directData (29 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 29 13 3560 (53,9) 1
  · change directData.mixedMaps[29]!.pairNumbers[13]! = 3560
    rw [mixed_numbers_code029]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (53,9) 1 5 12 4 29
      masks053 masks009 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[29]!.signs[13]! = 1
    rw [mixed_signs_code029]
    decide
  · exact Or.inl rfl

theorem mixed_row_code029_index014 :
    MixedNaturalRow directData (29 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 29 14 2607 (38,61) (-1)
  · change directData.mixedMaps[29]!.pairNumbers[14]! = 2607
    rw [mixed_numbers_code029]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (38,61) 9 0 4 1 29
      masks038 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[29]!.signs[14]! = (-1)
    rw [mixed_signs_code029]
    decide
  · exact Or.inr rfl

theorem mixed_row_code029_index015 :
    MixedNaturalRow directData (29 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 29 15 2805 (41,58) (-1)
  · change directData.mixedMaps[29]!.pairNumbers[15]! = 2805
    rw [mixed_numbers_code029]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (41,58) 5 0 8 1 29
      masks041 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[29]!.signs[15]! = (-1)
    rw [mixed_signs_code029]
    decide
  · exact Or.inr rfl

theorem mixed_row_code029_index016 :
    MixedNaturalRow directData (29 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 29 16 3927 (58,41) (-1)
  · change directData.mixedMaps[29]!.pairNumbers[16]! = 3927
    rw [mixed_numbers_code029]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (58,41) 8 1 5 0 29
      masks058 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[29]!.signs[16]! = (-1)
    rw [mixed_signs_code029]
    decide
  · exact Or.inr rfl

theorem mixed_row_code029_index017 :
    MixedNaturalRow directData (29 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 29 17 4125 (61,38) (-1)
  · change directData.mixedMaps[29]!.pairNumbers[17]! = 4125
    rw [mixed_numbers_code029]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (61,38) 4 1 9 0 29
      masks061 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[29]!.signs[17]! = (-1)
    rw [mixed_signs_code029]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code029 :
    ∀ i : Fin ((mixedCoordinates directData).gram 29).dimension,
      MixedRowSound directData (29 : Fin 256) i := by
  apply mixed_rows_of_natural directData 29 18 mixed_dimension_code029
  intro j
  fin_cases j
  · exact mixed_row_code029_index000
  · exact mixed_row_code029_index001
  · exact mixed_row_code029_index002
  · exact mixed_row_code029_index003
  · exact mixed_row_code029_index004
  · exact mixed_row_code029_index005
  · exact mixed_row_code029_index006
  · exact mixed_row_code029_index007
  · exact mixed_row_code029_index008
  · exact mixed_row_code029_index009
  · exact mixed_row_code029_index010
  · exact mixed_row_code029_index011
  · exact mixed_row_code029_index012
  · exact mixed_row_code029_index013
  · exact mixed_row_code029_index014
  · exact mixed_row_code029_index015
  · exact mixed_row_code029_index016
  · exact mixed_row_code029_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data
