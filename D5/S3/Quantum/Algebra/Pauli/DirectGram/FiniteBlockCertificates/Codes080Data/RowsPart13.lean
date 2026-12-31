/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/RowsPart13
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/RowsPart13.holo_row_code093_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes080Data.FactsPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code093_index000 :
    HoloNaturalRow directData (93 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 93 0 118 (sortPair 1 52) 1
  · change directData.holoMaps[93]!.pairNumbers[0]! = 118
    rw [holo_numbers_code093]
    decide
  · exact row_decode_of_list_query directData 118 (sortPair 1 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 52) 8 0 5 5 93
      masks001 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[93]!.signs[0]! = 1
    rw [holo_signs_code093]
    decide
  · exact Or.inl rfl

theorem holo_row_code093_index001 :
    HoloNaturalRow directData (93 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 93 1 548 (sortPair 8 48) 1
  · change directData.holoMaps[93]!.pairNumbers[1]! = 548
    rw [holo_numbers_code093]
    decide
  · exact row_decode_of_list_query directData 548 (sortPair 8 48) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 8 48) 4 4 9 1 93
      masks008 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[93]!.signs[1]! = 1
    rw [holo_signs_code093]
    decide
  · exact Or.inl rfl

theorem holo_row_code093_index002 :
    HoloNaturalRow directData (93 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 93 2 605 (sortPair 9 47) 1
  · change directData.holoMaps[93]!.pairNumbers[2]! = 605
    rw [holo_numbers_code093]
    decide
  · exact row_decode_of_list_query directData 605 (sortPair 9 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 9 47) 12 4 1 1 93
      masks009 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[93]!.signs[2]! = 1
    rw [holo_signs_code093]
    decide
  · exact Or.inl rfl

theorem holo_row_code093_index003 :
    HoloNaturalRow directData (93 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 93 3 665 (sortPair 10 50) 1
  · change directData.holoMaps[93]!.pairNumbers[3]! = 665
    rw [holo_numbers_code093]
    decide
  · exact row_decode_of_list_query directData 665 (sortPair 10 50) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 50) 12 12 1 9 93
      masks010 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[93]!.signs[3]! = 1
    rw [holo_signs_code093]
    decide
  · exact Or.inl rfl

theorem holo_row_code093_index004 :
    HoloNaturalRow directData (93 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 93 4 720 (sortPair 11 49) 1
  · change directData.holoMaps[93]!.pairNumbers[4]! = 720
    rw [holo_numbers_code093]
    decide
  · exact row_decode_of_list_query directData 720 (sortPair 11 49) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 49) 4 12 9 9 93
      masks011 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[93]!.signs[4]! = 1
    rw [holo_signs_code093]
    decide
  · exact Or.inl rfl

theorem holo_row_code093_index005 :
    HoloNaturalRow directData (93 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 93 5 373 (sortPair 5 53) (-1)
  · change directData.holoMaps[93]!.pairNumbers[5]! = 373
    rw [holo_numbers_code093]
    decide
  · exact row_decode_of_list_query directData 373 (sortPair 5 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 53) 12 0 1 5 93
      masks005 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[93]!.signs[5]! = (-1)
    rw [holo_signs_code093]
    decide
  · exact Or.inr rfl

theorem holo_row_code093_index006 :
    HoloNaturalRow directData (93 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 93 6 831 (sortPair 13 51) (-1)
  · change directData.holoMaps[93]!.pairNumbers[6]! = 831
    rw [holo_numbers_code093]
    decide
  · exact row_decode_of_list_query directData 831 (sortPair 13 51) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 13 51) 8 4 5 1 93
      masks013 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[93]!.signs[6]! = (-1)
    rw [holo_signs_code093]
    decide
  · exact Or.inr rfl

theorem holo_row_code093_index007 :
    HoloNaturalRow directData (93 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 93 7 1867 (sortPair 38 62) (-1)
  · change directData.holoMaps[93]!.pairNumbers[7]! = 1867
    rw [holo_numbers_code093]
    decide
  · exact row_decode_of_list_query directData 1867 (sortPair 38 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 38 62) 9 0 4 5 93
      masks038 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[93]!.signs[7]! = (-1)
    rw [holo_signs_code093]
    decide
  · exact Or.inr rfl

theorem holo_row_code093_index008 :
    HoloNaturalRow directData (93 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 93 8 1969 (sortPair 42 58) (-1)
  · change directData.holoMaps[93]!.pairNumbers[8]! = 1969
    rw [holo_numbers_code093]
    decide
  · exact row_decode_of_list_query directData 1969 (sortPair 42 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 42 58) 5 4 8 1 93
      masks042 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[93]!.signs[8]! = (-1)
    rw [holo_signs_code093]
    decide
  · exact Or.inr rfl

theorem holo_rows_code093 :
    ∀ i : Fin ((holoCoordinates directData).gram 93).dimension,
      HoloRowSound directData (93 : Fin 256) i := by
  apply holo_rows_of_natural directData 93 9 holo_dimension_code093
  intro j
  fin_cases j
  · exact holo_row_code093_index000
  · exact holo_row_code093_index001
  · exact holo_row_code093_index002
  · exact holo_row_code093_index003
  · exact holo_row_code093_index004
  · exact holo_row_code093_index005
  · exact holo_row_code093_index006
  · exact holo_row_code093_index007
  · exact holo_row_code093_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code093_index000 :
    MixedNaturalRow directData (93 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 93 0 119 (1,52) 1
  · change directData.mixedMaps[93]!.pairNumbers[0]! = 119
    rw [mixed_numbers_code093]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (1,52) 8 0 5 5 93
      masks001 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[93]!.signs[0]! = 1
    rw [mixed_signs_code093]
    decide
  · exact Or.inl rfl

theorem mixed_row_code093_index001 :
    MixedNaturalRow directData (93 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 93 1 584 (8,48) 1
  · change directData.mixedMaps[93]!.pairNumbers[1]! = 584
    rw [mixed_numbers_code093]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (8,48) 4 4 9 1 93
      masks008 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[93]!.signs[1]! = 1
    rw [mixed_signs_code093]
    decide
  · exact Or.inl rfl

theorem mixed_row_code093_index002 :
    MixedNaturalRow directData (93 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 93 2 650 (9,47) 1
  · change directData.mixedMaps[93]!.pairNumbers[2]! = 650
    rw [mixed_numbers_code093]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (9,47) 12 4 1 1 93
      masks009 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[93]!.signs[2]! = 1
    rw [mixed_signs_code093]
    decide
  · exact Or.inl rfl

theorem mixed_row_code093_index003 :
    MixedNaturalRow directData (93 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 93 3 720 (10,50) 1
  · change directData.mixedMaps[93]!.pairNumbers[3]! = 720
    rw [mixed_numbers_code093]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (10,50) 12 12 1 9 93
      masks010 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[93]!.signs[3]! = 1
    rw [mixed_signs_code093]
    decide
  · exact Or.inl rfl

theorem mixed_row_code093_index004 :
    MixedNaturalRow directData (93 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 93 4 786 (11,49) 1
  · change directData.mixedMaps[93]!.pairNumbers[4]! = 786
    rw [mixed_numbers_code093]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (11,49) 4 12 9 9 93
      masks011 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[93]!.signs[4]! = 1
    rw [mixed_signs_code093]
    decide
  · exact Or.inl rfl

theorem mixed_row_code093_index005 :
    MixedNaturalRow directData (93 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 93 5 388 (5,53) (-1)
  · change directData.mixedMaps[93]!.pairNumbers[5]! = 388
    rw [mixed_numbers_code093]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (5,53) 12 0 1 5 93
      masks005 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[93]!.signs[5]! = (-1)
    rw [mixed_signs_code093]
    decide
  · exact Or.inr rfl

theorem mixed_row_code093_index006 :
    MixedNaturalRow directData (93 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 93 6 922 (13,51) (-1)
  · change directData.mixedMaps[93]!.pairNumbers[6]! = 922
    rw [mixed_numbers_code093]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (13,51) 8 4 5 1 93
      masks013 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[93]!.signs[6]! = (-1)
    rw [mixed_signs_code093]
    decide
  · exact Or.inr rfl

theorem mixed_row_code093_index007 :
    MixedNaturalRow directData (93 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 93 7 3158 (47,9) 1
  · change directData.mixedMaps[93]!.pairNumbers[7]! = 3158
    rw [mixed_numbers_code093]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (47,9) 1 1 12 4 93
      masks047 masks009 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[93]!.signs[7]! = 1
    rw [mixed_signs_code093]
    decide
  · exact Or.inl rfl

theorem mixed_row_code093_index008 :
    MixedNaturalRow directData (93 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 93 8 3224 (48,8) 1
  · change directData.mixedMaps[93]!.pairNumbers[8]! = 3224
    rw [mixed_numbers_code093]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (48,8) 9 1 4 4 93
      masks048 masks008 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[93]!.signs[8]! = 1
    rw [mixed_signs_code093]
    decide
  · exact Or.inl rfl

theorem mixed_row_code093_index009 :
    MixedNaturalRow directData (93 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 93 9 3294 (49,11) 1
  · change directData.mixedMaps[93]!.pairNumbers[9]! = 3294
    rw [mixed_numbers_code093]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (49,11) 9 9 4 12 93
      masks049 masks011 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[93]!.signs[9]! = 1
    rw [mixed_signs_code093]
    decide
  · exact Or.inl rfl

theorem mixed_row_code093_index010 :
    MixedNaturalRow directData (93 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 93 10 3360 (50,10) 1
  · change directData.mixedMaps[93]!.pairNumbers[10]! = 3360
    rw [mixed_numbers_code093]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (50,10) 1 9 12 12 93
      masks050 masks010 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[93]!.signs[10]! = 1
    rw [mixed_signs_code093]
    decide
  · exact Or.inl rfl

theorem mixed_row_code093_index011 :
    MixedNaturalRow directData (93 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 93 11 3485 (52,1) 1
  · change directData.mixedMaps[93]!.pairNumbers[11]! = 3485
    rw [mixed_numbers_code093]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (52,1) 5 5 8 0 93
      masks052 masks001 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[93]!.signs[11]! = 1
    rw [mixed_signs_code093]
    decide
  · exact Or.inl rfl

theorem mixed_row_code093_index012 :
    MixedNaturalRow directData (93 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 93 12 3430 (51,13) (-1)
  · change directData.mixedMaps[93]!.pairNumbers[12]! = 3430
    rw [mixed_numbers_code093]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (51,13) 5 1 8 4 93
      masks051 masks013 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[93]!.signs[12]! = (-1)
    rw [mixed_signs_code093]
    decide
  · exact Or.inr rfl

theorem mixed_row_code093_index013 :
    MixedNaturalRow directData (93 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 93 13 3556 (53,5) (-1)
  · change directData.mixedMaps[93]!.pairNumbers[13]! = 3556
    rw [mixed_numbers_code093]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (53,5) 1 5 12 0 93
      masks053 masks005 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[93]!.signs[13]! = (-1)
    rw [mixed_signs_code093]
    decide
  · exact Or.inr rfl

theorem mixed_row_code093_index014 :
    MixedNaturalRow directData (93 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 93 14 2608 (38,62) (-1)
  · change directData.mixedMaps[93]!.pairNumbers[14]! = 2608
    rw [mixed_numbers_code093]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (38,62) 9 0 4 5 93
      masks038 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[93]!.signs[14]! = (-1)
    rw [mixed_signs_code093]
    decide
  · exact Or.inr rfl

theorem mixed_row_code093_index015 :
    MixedNaturalRow directData (93 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 93 15 2872 (42,58) (-1)
  · change directData.mixedMaps[93]!.pairNumbers[15]! = 2872
    rw [mixed_numbers_code093]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (42,58) 5 4 8 1 93
      masks042 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[93]!.signs[15]! = (-1)
    rw [mixed_signs_code093]
    decide
  · exact Or.inr rfl

theorem mixed_row_code093_index016 :
    MixedNaturalRow directData (93 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 93 16 3928 (58,42) (-1)
  · change directData.mixedMaps[93]!.pairNumbers[16]! = 3928
    rw [mixed_numbers_code093]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (58,42) 8 1 5 4 93
      masks058 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[93]!.signs[16]! = (-1)
    rw [mixed_signs_code093]
    decide
  · exact Or.inr rfl

theorem mixed_row_code093_index017 :
    MixedNaturalRow directData (93 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 93 17 4192 (62,38) (-1)
  · change directData.mixedMaps[93]!.pairNumbers[17]! = 4192
    rw [mixed_numbers_code093]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (62,38) 4 5 9 0 93
      masks062 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[93]!.signs[17]! = (-1)
    rw [mixed_signs_code093]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code093 :
    ∀ i : Fin ((mixedCoordinates directData).gram 93).dimension,
      MixedRowSound directData (93 : Fin 256) i := by
  apply mixed_rows_of_natural directData 93 18 mixed_dimension_code093
  intro j
  fin_cases j
  · exact mixed_row_code093_index000
  · exact mixed_row_code093_index001
  · exact mixed_row_code093_index002
  · exact mixed_row_code093_index003
  · exact mixed_row_code093_index004
  · exact mixed_row_code093_index005
  · exact mixed_row_code093_index006
  · exact mixed_row_code093_index007
  · exact mixed_row_code093_index008
  · exact mixed_row_code093_index009
  · exact mixed_row_code093_index010
  · exact mixed_row_code093_index011
  · exact mixed_row_code093_index012
  · exact mixed_row_code093_index013
  · exact mixed_row_code093_index014
  · exact mixed_row_code093_index015
  · exact mixed_row_code093_index016
  · exact mixed_row_code093_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data
