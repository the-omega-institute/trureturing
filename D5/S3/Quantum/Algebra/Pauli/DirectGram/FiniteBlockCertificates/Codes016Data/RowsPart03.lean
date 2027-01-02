/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/RowsPart03
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/RowsPart03.holo_row_code021_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes016Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code021_index000 :
    HoloNaturalRow directData (21 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 21 0 51 (sortPair 0 51) 1
  · change directData.holoMaps[21]!.pairNumbers[0]! = 51
    rw [holo_numbers_code021]
    decide
  · exact row_decode_of_list_query directData 51 (sortPair 0 51) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 51) 0 0 5 1 21
      masks000 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[21]!.signs[0]! = 1
    rw [holo_signs_code021]
    decide
  · exact Or.inl rfl

theorem holo_row_code021_index001 :
    HoloNaturalRow directData (21 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 21 1 305 (sortPair 4 47) 1
  · change directData.holoMaps[21]!.pairNumbers[1]! = 305
    rw [holo_numbers_code021]
    decide
  · exact row_decode_of_list_query directData 305 (sortPair 4 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 47) 4 0 1 1 21
      masks004 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[21]!.signs[1]! = 1
    rw [holo_signs_code021]
    decide
  · exact Or.inl rfl

theorem holo_row_code021_index002 :
    HoloNaturalRow directData (21 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 21 2 368 (sortPair 5 48) 1
  · change directData.holoMaps[21]!.pairNumbers[2]! = 368
    rw [holo_numbers_code021]
    decide
  · exact row_decode_of_list_query directData 368 (sortPair 5 48) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 48) 12 0 9 1 21
      masks005 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[21]!.signs[2]! = 1
    rw [holo_signs_code021]
    decide
  · exact Or.inl rfl

theorem holo_row_code021_index003 :
    HoloNaturalRow directData (21 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 21 3 430 (sortPair 6 49) 1
  · change directData.holoMaps[21]!.pairNumbers[3]! = 430
    rw [holo_numbers_code021]
    decide
  · exact row_decode_of_list_query directData 430 (sortPair 6 49) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 49) 12 8 9 9 21
      masks006 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[21]!.signs[3]! = 1
    rw [holo_signs_code021]
    decide
  · exact Or.inl rfl

theorem holo_row_code021_index004 :
    HoloNaturalRow directData (21 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 21 4 491 (sortPair 7 50) 1
  · change directData.holoMaps[21]!.pairNumbers[4]! = 491
    rw [holo_numbers_code021]
    decide
  · exact row_decode_of_list_query directData 491 (sortPair 7 50) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 50) 4 8 1 9 21
      masks007 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[21]!.signs[4]! = 1
    rw [holo_signs_code021]
    decide
  · exact Or.inl rfl

theorem holo_row_code021_index005 :
    HoloNaturalRow directData (21 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 21 5 1184 (sortPair 20 54) 1
  · change directData.holoMaps[21]!.pairNumbers[5]! = 1184
    rw [holo_numbers_code021]
    decide
  · exact row_decode_of_list_query directData 1184 (sortPair 20 54) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 20 54) 6 0 3 1 21
      masks020 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[21]!.signs[5]! = 1
    rw [holo_signs_code021]
    decide
  · exact Or.inl rfl

theorem holo_row_code021_index006 :
    HoloNaturalRow directData (21 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 21 6 1486 (sortPair 27 55) 1
  · change directData.holoMaps[21]!.pairNumbers[6]! = 1486
    rw [holo_numbers_code021]
    decide
  · exact row_decode_of_list_query directData 1486 (sortPair 27 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 27 55) 6 2 3 3 21
      masks027 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[21]!.signs[6]! = 1
    rw [holo_signs_code021]
    decide
  · exact Or.inl rfl

theorem holo_row_code021_index007 :
    HoloNaturalRow directData (21 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 21 7 1739 (sortPair 34 56) 1
  · change directData.holoMaps[21]!.pairNumbers[7]! = 1739
    rw [holo_numbers_code021]
    decide
  · exact row_decode_of_list_query directData 1739 (sortPair 34 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 34 56) 4 2 1 3 21
      masks034 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[21]!.signs[7]! = 1
    rw [holo_signs_code021]
    decide
  · exact Or.inl rfl

theorem holo_row_code021_index008 :
    HoloNaturalRow directData (21 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 21 8 553 (sortPair 8 53) 1
  · change directData.holoMaps[21]!.pairNumbers[8]! = 553
    rw [holo_numbers_code021]
    decide
  · exact row_decode_of_list_query directData 553 (sortPair 8 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 8 53) 4 4 1 5 21
      masks008 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[21]!.signs[8]! = 1
    rw [holo_signs_code021]
    decide
  · exact Or.inl rfl

theorem holo_row_code021_index009 :
    HoloNaturalRow directData (21 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 21 9 778 (sortPair 12 52) 1
  · change directData.holoMaps[21]!.pairNumbers[9]! = 778
    rw [holo_numbers_code021]
    decide
  · exact row_decode_of_list_query directData 778 (sortPair 12 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 12 52) 0 4 5 5 21
      masks012 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[21]!.signs[9]! = 1
    rw [holo_signs_code021]
    decide
  · exact Or.inl rfl

theorem holo_row_code021_index010 :
    HoloNaturalRow directData (21 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 21 10 1837 (sortPair 37 61) (-1)
  · change directData.holoMaps[21]!.pairNumbers[10]! = 1837
    rw [holo_numbers_code021]
    decide
  · exact row_decode_of_list_query directData 1837 (sortPair 37 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 37 61) 1 0 4 1 21
      masks037 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[21]!.signs[10]! = (-1)
    rw [holo_signs_code021]
    decide
  · exact Or.inr rfl

theorem holo_row_code021_index011 :
    HoloNaturalRow directData (21 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 21 11 1943 (sortPair 41 57) (-1)
  · change directData.holoMaps[21]!.pairNumbers[11]! = 1943
    rw [holo_numbers_code021]
    decide
  · exact row_decode_of_list_query directData 1943 (sortPair 41 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 41 57) 5 0 0 1 21
      masks041 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[21]!.signs[11]! = (-1)
    rw [holo_signs_code021]
    decide
  · exact Or.inr rfl

theorem holo_row_code021_index012 :
    HoloNaturalRow directData (21 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 21 12 1974 (sortPair 42 63) (-1)
  · change directData.holoMaps[21]!.pairNumbers[12]! = 1974
    rw [holo_numbers_code021]
    decide
  · exact row_decode_of_list_query directData 1974 (sortPair 42 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 42 63) 5 4 0 5 21
      masks042 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[21]!.signs[12]! = (-1)
    rw [holo_signs_code021]
    decide
  · exact Or.inr rfl

theorem holo_row_code021_index013 :
    HoloNaturalRow directData (21 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 21 13 1997 (sortPair 43 62) (-1)
  · change directData.holoMaps[21]!.pairNumbers[13]! = 1997
    rw [holo_numbers_code021]
    decide
  · exact row_decode_of_list_query directData 1997 (sortPair 43 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 43 62) 1 4 4 5 21
      masks043 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[21]!.signs[13]! = (-1)
    rw [holo_signs_code021]
    decide
  · exact Or.inr rfl

theorem holo_rows_code021 :
    ∀ i : Fin ((holoCoordinates directData).gram 21).dimension,
      HoloRowSound directData (21 : Fin 256) i := by
  apply holo_rows_of_natural directData 21 14 holo_dimension_code021
  intro j
  fin_cases j
  · exact holo_row_code021_index000
  · exact holo_row_code021_index001
  · exact holo_row_code021_index002
  · exact holo_row_code021_index003
  · exact holo_row_code021_index004
  · exact holo_row_code021_index005
  · exact holo_row_code021_index006
  · exact holo_row_code021_index007
  · exact holo_row_code021_index008
  · exact holo_row_code021_index009
  · exact holo_row_code021_index010
  · exact holo_row_code021_index011
  · exact holo_row_code021_index012
  · exact holo_row_code021_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code021_index000 :
    MixedNaturalRow directData (21 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 21 0 51 (0,51) 1
  · change directData.mixedMaps[21]!.pairNumbers[0]! = 51
    rw [mixed_numbers_code021]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (0,51) 0 0 5 1 21
      masks000 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[21]!.signs[0]! = 1
    rw [mixed_signs_code021]
    decide
  · exact Or.inl rfl

theorem mixed_row_code021_index001 :
    MixedNaturalRow directData (21 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 21 1 315 (4,47) 1
  · change directData.mixedMaps[21]!.pairNumbers[1]! = 315
    rw [mixed_numbers_code021]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (4,47) 4 0 1 1 21
      masks004 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[21]!.signs[1]! = 1
    rw [mixed_signs_code021]
    decide
  · exact Or.inl rfl

theorem mixed_row_code021_index002 :
    MixedNaturalRow directData (21 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 21 2 383 (5,48) 1
  · change directData.mixedMaps[21]!.pairNumbers[2]! = 383
    rw [mixed_numbers_code021]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (5,48) 12 0 9 1 21
      masks005 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[21]!.signs[2]! = 1
    rw [mixed_signs_code021]
    decide
  · exact Or.inl rfl

theorem mixed_row_code021_index003 :
    MixedNaturalRow directData (21 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 21 3 451 (6,49) 1
  · change directData.mixedMaps[21]!.pairNumbers[3]! = 451
    rw [mixed_numbers_code021]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (6,49) 12 8 9 9 21
      masks006 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[21]!.signs[3]! = 1
    rw [mixed_signs_code021]
    decide
  · exact Or.inl rfl

theorem mixed_row_code021_index004 :
    MixedNaturalRow directData (21 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 21 4 519 (7,50) 1
  · change directData.mixedMaps[21]!.pairNumbers[4]! = 519
    rw [mixed_numbers_code021]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (7,50) 4 8 1 9 21
      masks007 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[21]!.signs[4]! = 1
    rw [mixed_signs_code021]
    decide
  · exact Or.inl rfl

theorem mixed_row_code021_index005 :
    MixedNaturalRow directData (21 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 21 5 1394 (20,54) 1
  · change directData.mixedMaps[21]!.pairNumbers[5]! = 1394
    rw [mixed_numbers_code021]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (20,54) 6 0 3 1 21
      masks020 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[21]!.signs[5]! = 1
    rw [mixed_signs_code021]
    decide
  · exact Or.inl rfl

theorem mixed_row_code021_index006 :
    MixedNaturalRow directData (21 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 21 6 1864 (27,55) 1
  · change directData.mixedMaps[21]!.pairNumbers[6]! = 1864
    rw [mixed_numbers_code021]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (27,55) 6 2 3 3 21
      masks027 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[21]!.signs[6]! = 1
    rw [mixed_signs_code021]
    decide
  · exact Or.inl rfl

theorem mixed_row_code021_index007 :
    MixedNaturalRow directData (21 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 21 7 2334 (34,56) 1
  · change directData.mixedMaps[21]!.pairNumbers[7]! = 2334
    rw [mixed_numbers_code021]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (34,56) 4 2 1 3 21
      masks034 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[21]!.signs[7]! = 1
    rw [mixed_signs_code021]
    decide
  · exact Or.inl rfl

theorem mixed_row_code021_index008 :
    MixedNaturalRow directData (21 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 21 8 589 (8,53) 1
  · change directData.mixedMaps[21]!.pairNumbers[8]! = 589
    rw [mixed_numbers_code021]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (8,53) 4 4 1 5 21
      masks008 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[21]!.signs[8]! = 1
    rw [mixed_signs_code021]
    decide
  · exact Or.inl rfl

theorem mixed_row_code021_index009 :
    MixedNaturalRow directData (21 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 21 9 856 (12,52) 1
  · change directData.mixedMaps[21]!.pairNumbers[9]! = 856
    rw [mixed_numbers_code021]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (12,52) 0 4 5 5 21
      masks012 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[21]!.signs[9]! = 1
    rw [mixed_signs_code021]
    decide
  · exact Or.inl rfl

theorem mixed_row_code021_index010 :
    MixedNaturalRow directData (21 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 21 10 3153 (47,4) 1
  · change directData.mixedMaps[21]!.pairNumbers[10]! = 3153
    rw [mixed_numbers_code021]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (47,4) 1 1 4 0 21
      masks047 masks004 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[21]!.signs[10]! = 1
    rw [mixed_signs_code021]
    decide
  · exact Or.inl rfl

theorem mixed_row_code021_index011 :
    MixedNaturalRow directData (21 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 21 11 3221 (48,5) 1
  · change directData.mixedMaps[21]!.pairNumbers[11]! = 3221
    rw [mixed_numbers_code021]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (48,5) 9 1 12 0 21
      masks048 masks005 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[21]!.signs[11]! = 1
    rw [mixed_signs_code021]
    decide
  · exact Or.inl rfl

theorem mixed_row_code021_index012 :
    MixedNaturalRow directData (21 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 21 12 3289 (49,6) 1
  · change directData.mixedMaps[21]!.pairNumbers[12]! = 3289
    rw [mixed_numbers_code021]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (49,6) 9 9 12 8 21
      masks049 masks006 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[21]!.signs[12]! = 1
    rw [mixed_signs_code021]
    decide
  · exact Or.inl rfl

theorem mixed_row_code021_index013 :
    MixedNaturalRow directData (21 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 21 13 3357 (50,7) 1
  · change directData.mixedMaps[21]!.pairNumbers[13]! = 3357
    rw [mixed_numbers_code021]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (50,7) 1 9 4 8 21
      masks050 masks007 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[21]!.signs[13]! = 1
    rw [mixed_signs_code021]
    decide
  · exact Or.inl rfl

theorem mixed_row_code021_index014 :
    MixedNaturalRow directData (21 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 21 14 3638 (54,20) 1
  · change directData.mixedMaps[21]!.pairNumbers[14]! = 3638
    rw [mixed_numbers_code021]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (54,20) 3 1 6 0 21
      masks054 masks020 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[21]!.signs[14]! = 1
    rw [mixed_signs_code021]
    decide
  · exact Or.inl rfl

theorem mixed_row_code021_index015 :
    MixedNaturalRow directData (21 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 21 15 3712 (55,27) 1
  · change directData.mixedMaps[21]!.pairNumbers[15]! = 3712
    rw [mixed_numbers_code021]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (55,27) 3 3 6 2 21
      masks055 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[21]!.signs[15]! = 1
    rw [mixed_signs_code021]
    decide
  · exact Or.inl rfl

theorem mixed_row_code021_index016 :
    MixedNaturalRow directData (21 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 21 16 3786 (56,34) 1
  · change directData.mixedMaps[21]!.pairNumbers[16]! = 3786
    rw [mixed_numbers_code021]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (56,34) 1 3 4 2 21
      masks056 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[21]!.signs[16]! = 1
    rw [mixed_signs_code021]
    decide
  · exact Or.inl rfl

theorem mixed_row_code021_index017 :
    MixedNaturalRow directData (21 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 21 17 3417 (51,0) 1
  · change directData.mixedMaps[21]!.pairNumbers[17]! = 3417
    rw [mixed_numbers_code021]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (51,0) 5 1 0 0 21
      masks051 masks000 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[21]!.signs[17]! = 1
    rw [mixed_signs_code021]
    decide
  · exact Or.inl rfl

theorem mixed_row_code021_index018 :
    MixedNaturalRow directData (21 : Fin 256) 18 := by
  apply mixed_natural_row_of_queries directData 21 18 3496 (52,12) 1
  · change directData.mixedMaps[21]!.pairNumbers[18]! = 3496
    rw [mixed_numbers_code021]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (52,12) 5 5 0 4 21
      masks052 masks012 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[21]!.signs[18]! = 1
    rw [mixed_signs_code021]
    decide
  · exact Or.inl rfl

theorem mixed_row_code021_index019 :
    MixedNaturalRow directData (21 : Fin 256) 19 := by
  apply mixed_natural_row_of_queries directData 21 19 3559 (53,8) 1
  · change directData.mixedMaps[21]!.pairNumbers[19]! = 3559
    rw [mixed_numbers_code021]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (53,8) 1 5 4 4 21
      masks053 masks008 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[21]!.signs[19]! = 1
    rw [mixed_signs_code021]
    decide
  · exact Or.inl rfl

theorem mixed_row_code021_index020 :
    MixedNaturalRow directData (21 : Fin 256) 20 := by
  apply mixed_natural_row_of_queries directData 21 20 2540 (37,61) (-1)
  · change directData.mixedMaps[21]!.pairNumbers[20]! = 2540
    rw [mixed_numbers_code021]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (37,61) 1 0 4 1 21
      masks037 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[21]!.signs[20]! = (-1)
    rw [mixed_signs_code021]
    decide
  · exact Or.inr rfl

theorem mixed_row_code021_index021 :
    MixedNaturalRow directData (21 : Fin 256) 21 := by
  apply mixed_natural_row_of_queries directData 21 21 2804 (41,57) (-1)
  · change directData.mixedMaps[21]!.pairNumbers[21]! = 2804
    rw [mixed_numbers_code021]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (41,57) 5 0 0 1 21
      masks041 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[21]!.signs[21]! = (-1)
    rw [mixed_signs_code021]
    decide
  · exact Or.inr rfl

theorem mixed_row_code021_index022 :
    MixedNaturalRow directData (21 : Fin 256) 22 := by
  apply mixed_natural_row_of_queries directData 21 22 2877 (42,63) (-1)
  · change directData.mixedMaps[21]!.pairNumbers[22]! = 2877
    rw [mixed_numbers_code021]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (42,63) 5 4 0 5 21
      masks042 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[21]!.signs[22]! = (-1)
    rw [mixed_signs_code021]
    decide
  · exact Or.inr rfl

theorem mixed_row_code021_index023 :
    MixedNaturalRow directData (21 : Fin 256) 23 := by
  apply mixed_natural_row_of_queries directData 21 23 2943 (43,62) (-1)
  · change directData.mixedMaps[21]!.pairNumbers[23]! = 2943
    rw [mixed_numbers_code021]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (43,62) 1 4 4 5 21
      masks043 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[21]!.signs[23]! = (-1)
    rw [mixed_signs_code021]
    decide
  · exact Or.inr rfl

theorem mixed_row_code021_index024 :
    MixedNaturalRow directData (21 : Fin 256) 24 := by
  apply mixed_natural_row_of_queries directData 21 24 3860 (57,41) (-1)
  · change directData.mixedMaps[21]!.pairNumbers[24]! = 3860
    rw [mixed_numbers_code021]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (57,41) 0 1 5 0 21
      masks057 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[21]!.signs[24]! = (-1)
    rw [mixed_signs_code021]
    decide
  · exact Or.inr rfl

theorem mixed_row_code021_index025 :
    MixedNaturalRow directData (21 : Fin 256) 25 := by
  apply mixed_natural_row_of_queries directData 21 25 4124 (61,37) (-1)
  · change directData.mixedMaps[21]!.pairNumbers[25]! = 4124
    rw [mixed_numbers_code021]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (61,37) 4 1 1 0 21
      masks061 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[21]!.signs[25]! = (-1)
    rw [mixed_signs_code021]
    decide
  · exact Or.inr rfl

theorem mixed_row_code021_index026 :
    MixedNaturalRow directData (21 : Fin 256) 26 := by
  apply mixed_natural_row_of_queries directData 21 26 4197 (62,43) (-1)
  · change directData.mixedMaps[21]!.pairNumbers[26]! = 4197
    rw [mixed_numbers_code021]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (62,43) 4 5 1 4 21
      masks062 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[21]!.signs[26]! = (-1)
    rw [mixed_signs_code021]
    decide
  · exact Or.inr rfl

theorem mixed_row_code021_index027 :
    MixedNaturalRow directData (21 : Fin 256) 27 := by
  apply mixed_natural_row_of_queries directData 21 27 4263 (63,42) (-1)
  · change directData.mixedMaps[21]!.pairNumbers[27]! = 4263
    rw [mixed_numbers_code021]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (63,42) 0 5 5 4 21
      masks063 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[21]!.signs[27]! = (-1)
    rw [mixed_signs_code021]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code021 :
    ∀ i : Fin ((mixedCoordinates directData).gram 21).dimension,
      MixedRowSound directData (21 : Fin 256) i := by
  apply mixed_rows_of_natural directData 21 28 mixed_dimension_code021
  intro j
  fin_cases j
  · exact mixed_row_code021_index000
  · exact mixed_row_code021_index001
  · exact mixed_row_code021_index002
  · exact mixed_row_code021_index003
  · exact mixed_row_code021_index004
  · exact mixed_row_code021_index005
  · exact mixed_row_code021_index006
  · exact mixed_row_code021_index007
  · exact mixed_row_code021_index008
  · exact mixed_row_code021_index009
  · exact mixed_row_code021_index010
  · exact mixed_row_code021_index011
  · exact mixed_row_code021_index012
  · exact mixed_row_code021_index013
  · exact mixed_row_code021_index014
  · exact mixed_row_code021_index015
  · exact mixed_row_code021_index016
  · exact mixed_row_code021_index017
  · exact mixed_row_code021_index018
  · exact mixed_row_code021_index019
  · exact mixed_row_code021_index020
  · exact mixed_row_code021_index021
  · exact mixed_row_code021_index022
  · exact mixed_row_code021_index023
  · exact mixed_row_code021_index024
  · exact mixed_row_code021_index025
  · exact mixed_row_code021_index026
  · exact mixed_row_code021_index027

end PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data
