/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/RowsPart13
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/RowsPart13.holo_row_code157_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes144Data.FactsPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code157_index000 :
    HoloNaturalRow directData (157 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 157 0 182 (sortPair 2 51) 1
  · change directData.holoMaps[157]!.pairNumbers[0]! = 182
    rw [holo_numbers_code157]
    decide
  · exact row_decode_of_list_query directData 182 (sortPair 2 51) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 51) 8 8 5 1 157
      masks002 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[157]!.signs[0]! = 1
    rw [holo_signs_code157]
    decide
  · exact Or.inl rfl

theorem holo_row_code157_index001 :
    HoloNaturalRow directData (157 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 157 1 307 (sortPair 4 49) 1
  · change directData.holoMaps[157]!.pairNumbers[1]! = 307
    rw [holo_numbers_code157]
    decide
  · exact row_decode_of_list_query directData 307 (sortPair 4 49) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 49) 4 0 9 9 157
      masks004 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[157]!.signs[1]! = 1
    rw [holo_signs_code157]
    decide
  · exact Or.inl rfl

theorem holo_row_code157_index002 :
    HoloNaturalRow directData (157 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 157 2 428 (sortPair 6 47) 1
  · change directData.holoMaps[157]!.pairNumbers[2]! = 428
    rw [holo_numbers_code157]
    decide
  · exact row_decode_of_list_query directData 428 (sortPair 6 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 47) 12 8 1 1 157
      masks006 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[157]!.signs[2]! = 1
    rw [holo_signs_code157]
    decide
  · exact Or.inl rfl

theorem holo_row_code157_index003 :
    HoloNaturalRow directData (157 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 157 3 370 (sortPair 5 50) (-1)
  · change directData.holoMaps[157]!.pairNumbers[3]! = 370
    rw [holo_numbers_code157]
    decide
  · exact row_decode_of_list_query directData 370 (sortPair 5 50) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 50) 12 0 1 9 157
      masks005 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[157]!.signs[3]! = (-1)
    rw [holo_signs_code157]
    decide
  · exact Or.inr rfl

theorem holo_row_code157_index004 :
    HoloNaturalRow directData (157 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 157 4 489 (sortPair 7 48) (-1)
  · change directData.holoMaps[157]!.pairNumbers[4]! = 489
    rw [holo_numbers_code157]
    decide
  · exact row_decode_of_list_query directData 489 (sortPair 7 48) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 48) 4 8 9 1 157
      masks007 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[157]!.signs[4]! = (-1)
    rw [holo_signs_code157]
    decide
  · exact Or.inr rfl

theorem holo_row_code157_index005 :
    HoloNaturalRow directData (157 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 157 5 668 (sortPair 10 53) 1
  · change directData.holoMaps[157]!.pairNumbers[5]! = 668
    rw [holo_numbers_code157]
    decide
  · exact row_decode_of_list_query directData 668 (sortPair 10 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 53) 12 12 1 5 157
      masks010 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[157]!.signs[5]! = 1
    rw [holo_signs_code157]
    decide
  · exact Or.inl rfl

theorem holo_row_code157_index006 :
    HoloNaturalRow directData (157 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 157 6 885 (sortPair 14 52) 1
  · change directData.holoMaps[157]!.pairNumbers[6]! = 885
    rw [holo_numbers_code157]
    decide
  · exact row_decode_of_list_query directData 885 (sortPair 14 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 52) 8 12 5 5 157
      masks014 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[157]!.signs[6]! = 1
    rw [holo_signs_code157]
    decide
  · exact Or.inl rfl

theorem holo_row_code157_index007 :
    HoloNaturalRow directData (157 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 157 7 1894 (sortPair 39 61) (-1)
  · change directData.holoMaps[157]!.pairNumbers[7]! = 1894
    rw [holo_numbers_code157]
    decide
  · exact row_decode_of_list_query directData 1894 (sortPair 39 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 39 61) 9 8 4 1 157
      masks039 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[157]!.signs[7]! = (-1)
    rw [holo_signs_code157]
    decide
  · exact Or.inr rfl

theorem holo_row_code157_index008 :
    HoloNaturalRow directData (157 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 157 8 1945 (sortPair 41 59) (-1)
  · change directData.holoMaps[157]!.pairNumbers[8]! = 1945
    rw [holo_numbers_code157]
    decide
  · exact row_decode_of_list_query directData 1945 (sortPair 41 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 41 59) 5 0 8 9 157
      masks041 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[157]!.signs[8]! = (-1)
    rw [holo_signs_code157]
    decide
  · exact Or.inr rfl

theorem holo_rows_code157 :
    ∀ i : Fin ((holoCoordinates directData).gram 157).dimension,
      HoloRowSound directData (157 : Fin 256) i := by
  apply holo_rows_of_natural directData 157 9 holo_dimension_code157
  intro j
  fin_cases j
  · exact holo_row_code157_index000
  · exact holo_row_code157_index001
  · exact holo_row_code157_index002
  · exact holo_row_code157_index003
  · exact holo_row_code157_index004
  · exact holo_row_code157_index005
  · exact holo_row_code157_index006
  · exact holo_row_code157_index007
  · exact holo_row_code157_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code157_index000 :
    MixedNaturalRow directData (157 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 157 0 185 (2,51) 1
  · change directData.mixedMaps[157]!.pairNumbers[0]! = 185
    rw [mixed_numbers_code157]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (2,51) 8 8 5 1 157
      masks002 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[157]!.signs[0]! = 1
    rw [mixed_signs_code157]
    decide
  · exact Or.inl rfl

theorem mixed_row_code157_index001 :
    MixedNaturalRow directData (157 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 157 1 317 (4,49) 1
  · change directData.mixedMaps[157]!.pairNumbers[1]! = 317
    rw [mixed_numbers_code157]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (4,49) 4 0 9 9 157
      masks004 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[157]!.signs[1]! = 1
    rw [mixed_signs_code157]
    decide
  · exact Or.inl rfl

theorem mixed_row_code157_index002 :
    MixedNaturalRow directData (157 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 157 2 449 (6,47) 1
  · change directData.mixedMaps[157]!.pairNumbers[2]! = 449
    rw [mixed_numbers_code157]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (6,47) 12 8 1 1 157
      masks006 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[157]!.signs[2]! = 1
    rw [mixed_signs_code157]
    decide
  · exact Or.inl rfl

theorem mixed_row_code157_index003 :
    MixedNaturalRow directData (157 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 157 3 385 (5,50) (-1)
  · change directData.mixedMaps[157]!.pairNumbers[3]! = 385
    rw [mixed_numbers_code157]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (5,50) 12 0 1 9 157
      masks005 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[157]!.signs[3]! = (-1)
    rw [mixed_signs_code157]
    decide
  · exact Or.inr rfl

theorem mixed_row_code157_index004 :
    MixedNaturalRow directData (157 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 157 4 517 (7,48) (-1)
  · change directData.mixedMaps[157]!.pairNumbers[4]! = 517
    rw [mixed_numbers_code157]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (7,48) 4 8 9 1 157
      masks007 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[157]!.signs[4]! = (-1)
    rw [mixed_signs_code157]
    decide
  · exact Or.inr rfl

theorem mixed_row_code157_index005 :
    MixedNaturalRow directData (157 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 157 5 723 (10,53) 1
  · change directData.mixedMaps[157]!.pairNumbers[5]! = 723
    rw [mixed_numbers_code157]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (10,53) 12 12 1 5 157
      masks010 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[157]!.signs[5]! = 1
    rw [mixed_signs_code157]
    decide
  · exact Or.inl rfl

theorem mixed_row_code157_index006 :
    MixedNaturalRow directData (157 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 157 6 990 (14,52) 1
  · change directData.mixedMaps[157]!.pairNumbers[6]! = 990
    rw [mixed_numbers_code157]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (14,52) 8 12 5 5 157
      masks014 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[157]!.signs[6]! = 1
    rw [mixed_signs_code157]
    decide
  · exact Or.inl rfl

theorem mixed_row_code157_index007 :
    MixedNaturalRow directData (157 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 157 7 3155 (47,6) 1
  · change directData.mixedMaps[157]!.pairNumbers[7]! = 3155
    rw [mixed_numbers_code157]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (47,6) 1 1 12 8 157
      masks047 masks006 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[157]!.signs[7]! = 1
    rw [mixed_signs_code157]
    decide
  · exact Or.inl rfl

theorem mixed_row_code157_index008 :
    MixedNaturalRow directData (157 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 157 8 3287 (49,4) 1
  · change directData.mixedMaps[157]!.pairNumbers[8]! = 3287
    rw [mixed_numbers_code157]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (49,4) 9 9 4 0 157
      masks049 masks004 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[157]!.signs[8]! = 1
    rw [mixed_signs_code157]
    decide
  · exact Or.inl rfl

theorem mixed_row_code157_index009 :
    MixedNaturalRow directData (157 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 157 9 3223 (48,7) (-1)
  · change directData.mixedMaps[157]!.pairNumbers[9]! = 3223
    rw [mixed_numbers_code157]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (48,7) 9 1 4 8 157
      masks048 masks007 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[157]!.signs[9]! = (-1)
    rw [mixed_signs_code157]
    decide
  · exact Or.inr rfl

theorem mixed_row_code157_index010 :
    MixedNaturalRow directData (157 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 157 10 3355 (50,5) (-1)
  · change directData.mixedMaps[157]!.pairNumbers[10]! = 3355
    rw [mixed_numbers_code157]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (50,5) 1 9 12 0 157
      masks050 masks005 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[157]!.signs[10]! = (-1)
    rw [mixed_signs_code157]
    decide
  · exact Or.inr rfl

theorem mixed_row_code157_index011 :
    MixedNaturalRow directData (157 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 157 11 3419 (51,2) 1
  · change directData.mixedMaps[157]!.pairNumbers[11]! = 3419
    rw [mixed_numbers_code157]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (51,2) 5 1 8 8 157
      masks051 masks002 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[157]!.signs[11]! = 1
    rw [mixed_signs_code157]
    decide
  · exact Or.inl rfl

theorem mixed_row_code157_index012 :
    MixedNaturalRow directData (157 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 157 12 3498 (52,14) 1
  · change directData.mixedMaps[157]!.pairNumbers[12]! = 3498
    rw [mixed_numbers_code157]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (52,14) 5 5 8 12 157
      masks052 masks014 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[157]!.signs[12]! = 1
    rw [mixed_signs_code157]
    decide
  · exact Or.inl rfl

theorem mixed_row_code157_index013 :
    MixedNaturalRow directData (157 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 157 13 3561 (53,10) 1
  · change directData.mixedMaps[157]!.pairNumbers[13]! = 3561
    rw [mixed_numbers_code157]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (53,10) 1 5 12 12 157
      masks053 masks010 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[157]!.signs[13]! = 1
    rw [mixed_signs_code157]
    decide
  · exact Or.inl rfl

theorem mixed_row_code157_index014 :
    MixedNaturalRow directData (157 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 157 14 2674 (39,61) (-1)
  · change directData.mixedMaps[157]!.pairNumbers[14]! = 2674
    rw [mixed_numbers_code157]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (39,61) 9 8 4 1 157
      masks039 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[157]!.signs[14]! = (-1)
    rw [mixed_signs_code157]
    decide
  · exact Or.inr rfl

theorem mixed_row_code157_index015 :
    MixedNaturalRow directData (157 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 157 15 2806 (41,59) (-1)
  · change directData.mixedMaps[157]!.pairNumbers[15]! = 2806
    rw [mixed_numbers_code157]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (41,59) 5 0 8 9 157
      masks041 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[157]!.signs[15]! = (-1)
    rw [mixed_signs_code157]
    decide
  · exact Or.inr rfl

theorem mixed_row_code157_index016 :
    MixedNaturalRow directData (157 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 157 16 3994 (59,41) (-1)
  · change directData.mixedMaps[157]!.pairNumbers[16]! = 3994
    rw [mixed_numbers_code157]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (59,41) 8 9 5 0 157
      masks059 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[157]!.signs[16]! = (-1)
    rw [mixed_signs_code157]
    decide
  · exact Or.inr rfl

theorem mixed_row_code157_index017 :
    MixedNaturalRow directData (157 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 157 17 4126 (61,39) (-1)
  · change directData.mixedMaps[157]!.pairNumbers[17]! = 4126
    rw [mixed_numbers_code157]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (61,39) 4 1 9 8 157
      masks061 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[157]!.signs[17]! = (-1)
    rw [mixed_signs_code157]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code157 :
    ∀ i : Fin ((mixedCoordinates directData).gram 157).dimension,
      MixedRowSound directData (157 : Fin 256) i := by
  apply mixed_rows_of_natural directData 157 18 mixed_dimension_code157
  intro j
  fin_cases j
  · exact mixed_row_code157_index000
  · exact mixed_row_code157_index001
  · exact mixed_row_code157_index002
  · exact mixed_row_code157_index003
  · exact mixed_row_code157_index004
  · exact mixed_row_code157_index005
  · exact mixed_row_code157_index006
  · exact mixed_row_code157_index007
  · exact mixed_row_code157_index008
  · exact mixed_row_code157_index009
  · exact mixed_row_code157_index010
  · exact mixed_row_code157_index011
  · exact mixed_row_code157_index012
  · exact mixed_row_code157_index013
  · exact mixed_row_code157_index014
  · exact mixed_row_code157_index015
  · exact mixed_row_code157_index016
  · exact mixed_row_code157_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data
