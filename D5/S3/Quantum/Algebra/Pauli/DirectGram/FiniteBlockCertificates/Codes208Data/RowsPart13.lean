/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/RowsPart13
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/RowsPart13.holo_row_code221_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes208Data.FactsPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code221_index000 :
    HoloNaturalRow directData (221 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 221 0 183 (sortPair 2 52) 1
  · change directData.holoMaps[221]!.pairNumbers[0]! = 183
    rw [holo_numbers_code221]
    decide
  · exact row_decode_of_list_query directData 183 (sortPair 2 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 52) 8 8 5 5 221
      masks002 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[221]!.signs[0]! = 1
    rw [holo_signs_code221]
    decide
  · exact Or.inl rfl

theorem holo_row_code221_index001 :
    HoloNaturalRow directData (221 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 221 1 549 (sortPair 8 49) 1
  · change directData.holoMaps[221]!.pairNumbers[1]! = 549
    rw [holo_numbers_code221]
    decide
  · exact row_decode_of_list_query directData 549 (sortPair 8 49) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 8 49) 4 4 9 9 221
      masks008 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[221]!.signs[1]! = 1
    rw [holo_signs_code221]
    decide
  · exact Or.inl rfl

theorem holo_row_code221_index002 :
    HoloNaturalRow directData (221 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 221 2 662 (sortPair 10 47) 1
  · change directData.holoMaps[221]!.pairNumbers[2]! = 662
    rw [holo_numbers_code221]
    decide
  · exact row_decode_of_list_query directData 662 (sortPair 10 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 47) 12 12 1 1 221
      masks010 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[221]!.signs[2]! = 1
    rw [holo_signs_code221]
    decide
  · exact Or.inl rfl

theorem holo_row_code221_index003 :
    HoloNaturalRow directData (221 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 221 3 608 (sortPair 9 50) (-1)
  · change directData.holoMaps[221]!.pairNumbers[3]! = 608
    rw [holo_numbers_code221]
    decide
  · exact row_decode_of_list_query directData 608 (sortPair 9 50) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 9 50) 12 4 1 9 221
      masks009 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[221]!.signs[3]! = (-1)
    rw [holo_signs_code221]
    decide
  · exact Or.inr rfl

theorem holo_row_code221_index004 :
    HoloNaturalRow directData (221 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 221 4 719 (sortPair 11 48) (-1)
  · change directData.holoMaps[221]!.pairNumbers[4]! = 719
    rw [holo_numbers_code221]
    decide
  · exact row_decode_of_list_query directData 719 (sortPair 11 48) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 48) 4 12 9 1 221
      masks011 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[221]!.signs[4]! = (-1)
    rw [holo_signs_code221]
    decide
  · exact Or.inr rfl

theorem holo_row_code221_index005 :
    HoloNaturalRow directData (221 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 221 5 434 (sortPair 6 53) (-1)
  · change directData.holoMaps[221]!.pairNumbers[5]! = 434
    rw [holo_numbers_code221]
    decide
  · exact row_decode_of_list_query directData 434 (sortPair 6 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 53) 12 8 1 5 221
      masks006 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[221]!.signs[5]! = (-1)
    rw [holo_signs_code221]
    decide
  · exact Or.inr rfl

theorem holo_row_code221_index006 :
    HoloNaturalRow directData (221 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 221 6 884 (sortPair 14 51) (-1)
  · change directData.holoMaps[221]!.pairNumbers[6]! = 884
    rw [holo_numbers_code221]
    decide
  · exact row_decode_of_list_query directData 884 (sortPair 14 51) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 51) 8 12 5 1 221
      masks014 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[221]!.signs[6]! = (-1)
    rw [holo_signs_code221]
    decide
  · exact Or.inr rfl

theorem holo_row_code221_index007 :
    HoloNaturalRow directData (221 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 221 7 1895 (sortPair 39 62) (-1)
  · change directData.holoMaps[221]!.pairNumbers[7]! = 1895
    rw [holo_numbers_code221]
    decide
  · exact row_decode_of_list_query directData 1895 (sortPair 39 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 39 62) 9 8 4 5 221
      masks039 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[221]!.signs[7]! = (-1)
    rw [holo_signs_code221]
    decide
  · exact Or.inr rfl

theorem holo_row_code221_index008 :
    HoloNaturalRow directData (221 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 221 8 1970 (sortPair 42 59) (-1)
  · change directData.holoMaps[221]!.pairNumbers[8]! = 1970
    rw [holo_numbers_code221]
    decide
  · exact row_decode_of_list_query directData 1970 (sortPair 42 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 42 59) 5 4 8 9 221
      masks042 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[221]!.signs[8]! = (-1)
    rw [holo_signs_code221]
    decide
  · exact Or.inr rfl

theorem holo_rows_code221 :
    ∀ i : Fin ((holoCoordinates directData).gram 221).dimension,
      HoloRowSound directData (221 : Fin 256) i := by
  apply holo_rows_of_natural directData 221 9 holo_dimension_code221
  intro j
  fin_cases j
  · exact holo_row_code221_index000
  · exact holo_row_code221_index001
  · exact holo_row_code221_index002
  · exact holo_row_code221_index003
  · exact holo_row_code221_index004
  · exact holo_row_code221_index005
  · exact holo_row_code221_index006
  · exact holo_row_code221_index007
  · exact holo_row_code221_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code221_index000 :
    MixedNaturalRow directData (221 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 221 0 186 (2,52) 1
  · change directData.mixedMaps[221]!.pairNumbers[0]! = 186
    rw [mixed_numbers_code221]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (2,52) 8 8 5 5 221
      masks002 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[221]!.signs[0]! = 1
    rw [mixed_signs_code221]
    decide
  · exact Or.inl rfl

theorem mixed_row_code221_index001 :
    MixedNaturalRow directData (221 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 221 1 585 (8,49) 1
  · change directData.mixedMaps[221]!.pairNumbers[1]! = 585
    rw [mixed_numbers_code221]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (8,49) 4 4 9 9 221
      masks008 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[221]!.signs[1]! = 1
    rw [mixed_signs_code221]
    decide
  · exact Or.inl rfl

theorem mixed_row_code221_index002 :
    MixedNaturalRow directData (221 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 221 2 717 (10,47) 1
  · change directData.mixedMaps[221]!.pairNumbers[2]! = 717
    rw [mixed_numbers_code221]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (10,47) 12 12 1 1 221
      masks010 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[221]!.signs[2]! = 1
    rw [mixed_signs_code221]
    decide
  · exact Or.inl rfl

theorem mixed_row_code221_index003 :
    MixedNaturalRow directData (221 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 221 3 653 (9,50) (-1)
  · change directData.mixedMaps[221]!.pairNumbers[3]! = 653
    rw [mixed_numbers_code221]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (9,50) 12 4 1 9 221
      masks009 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[221]!.signs[3]! = (-1)
    rw [mixed_signs_code221]
    decide
  · exact Or.inr rfl

theorem mixed_row_code221_index004 :
    MixedNaturalRow directData (221 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 221 4 785 (11,48) (-1)
  · change directData.mixedMaps[221]!.pairNumbers[4]! = 785
    rw [mixed_numbers_code221]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (11,48) 4 12 9 1 221
      masks011 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[221]!.signs[4]! = (-1)
    rw [mixed_signs_code221]
    decide
  · exact Or.inr rfl

theorem mixed_row_code221_index005 :
    MixedNaturalRow directData (221 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 221 5 455 (6,53) (-1)
  · change directData.mixedMaps[221]!.pairNumbers[5]! = 455
    rw [mixed_numbers_code221]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (6,53) 12 8 1 5 221
      masks006 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[221]!.signs[5]! = (-1)
    rw [mixed_signs_code221]
    decide
  · exact Or.inr rfl

theorem mixed_row_code221_index006 :
    MixedNaturalRow directData (221 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 221 6 989 (14,51) (-1)
  · change directData.mixedMaps[221]!.pairNumbers[6]! = 989
    rw [mixed_numbers_code221]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (14,51) 8 12 5 1 221
      masks014 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[221]!.signs[6]! = (-1)
    rw [mixed_signs_code221]
    decide
  · exact Or.inr rfl

theorem mixed_row_code221_index007 :
    MixedNaturalRow directData (221 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 221 7 3159 (47,10) 1
  · change directData.mixedMaps[221]!.pairNumbers[7]! = 3159
    rw [mixed_numbers_code221]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (47,10) 1 1 12 12 221
      masks047 masks010 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[221]!.signs[7]! = 1
    rw [mixed_signs_code221]
    decide
  · exact Or.inl rfl

theorem mixed_row_code221_index008 :
    MixedNaturalRow directData (221 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 221 8 3291 (49,8) 1
  · change directData.mixedMaps[221]!.pairNumbers[8]! = 3291
    rw [mixed_numbers_code221]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (49,8) 9 9 4 4 221
      masks049 masks008 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[221]!.signs[8]! = 1
    rw [mixed_signs_code221]
    decide
  · exact Or.inl rfl

theorem mixed_row_code221_index009 :
    MixedNaturalRow directData (221 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 221 9 3227 (48,11) (-1)
  · change directData.mixedMaps[221]!.pairNumbers[9]! = 3227
    rw [mixed_numbers_code221]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (48,11) 9 1 4 12 221
      masks048 masks011 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[221]!.signs[9]! = (-1)
    rw [mixed_signs_code221]
    decide
  · exact Or.inr rfl

theorem mixed_row_code221_index010 :
    MixedNaturalRow directData (221 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 221 10 3359 (50,9) (-1)
  · change directData.mixedMaps[221]!.pairNumbers[10]! = 3359
    rw [mixed_numbers_code221]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (50,9) 1 9 12 4 221
      masks050 masks009 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[221]!.signs[10]! = (-1)
    rw [mixed_signs_code221]
    decide
  · exact Or.inr rfl

theorem mixed_row_code221_index011 :
    MixedNaturalRow directData (221 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 221 11 3486 (52,2) 1
  · change directData.mixedMaps[221]!.pairNumbers[11]! = 3486
    rw [mixed_numbers_code221]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (52,2) 5 5 8 8 221
      masks052 masks002 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[221]!.signs[11]! = 1
    rw [mixed_signs_code221]
    decide
  · exact Or.inl rfl

theorem mixed_row_code221_index012 :
    MixedNaturalRow directData (221 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 221 12 3431 (51,14) (-1)
  · change directData.mixedMaps[221]!.pairNumbers[12]! = 3431
    rw [mixed_numbers_code221]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (51,14) 5 1 8 12 221
      masks051 masks014 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[221]!.signs[12]! = (-1)
    rw [mixed_signs_code221]
    decide
  · exact Or.inr rfl

theorem mixed_row_code221_index013 :
    MixedNaturalRow directData (221 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 221 13 3557 (53,6) (-1)
  · change directData.mixedMaps[221]!.pairNumbers[13]! = 3557
    rw [mixed_numbers_code221]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (53,6) 1 5 12 8 221
      masks053 masks006 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[221]!.signs[13]! = (-1)
    rw [mixed_signs_code221]
    decide
  · exact Or.inr rfl

theorem mixed_row_code221_index014 :
    MixedNaturalRow directData (221 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 221 14 2675 (39,62) (-1)
  · change directData.mixedMaps[221]!.pairNumbers[14]! = 2675
    rw [mixed_numbers_code221]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (39,62) 9 8 4 5 221
      masks039 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[221]!.signs[14]! = (-1)
    rw [mixed_signs_code221]
    decide
  · exact Or.inr rfl

theorem mixed_row_code221_index015 :
    MixedNaturalRow directData (221 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 221 15 2873 (42,59) (-1)
  · change directData.mixedMaps[221]!.pairNumbers[15]! = 2873
    rw [mixed_numbers_code221]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (42,59) 5 4 8 9 221
      masks042 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[221]!.signs[15]! = (-1)
    rw [mixed_signs_code221]
    decide
  · exact Or.inr rfl

theorem mixed_row_code221_index016 :
    MixedNaturalRow directData (221 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 221 16 3995 (59,42) (-1)
  · change directData.mixedMaps[221]!.pairNumbers[16]! = 3995
    rw [mixed_numbers_code221]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (59,42) 8 9 5 4 221
      masks059 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[221]!.signs[16]! = (-1)
    rw [mixed_signs_code221]
    decide
  · exact Or.inr rfl

theorem mixed_row_code221_index017 :
    MixedNaturalRow directData (221 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 221 17 4193 (62,39) (-1)
  · change directData.mixedMaps[221]!.pairNumbers[17]! = 4193
    rw [mixed_numbers_code221]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (62,39) 4 5 9 8 221
      masks062 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[221]!.signs[17]! = (-1)
    rw [mixed_signs_code221]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code221 :
    ∀ i : Fin ((mixedCoordinates directData).gram 221).dimension,
      MixedRowSound directData (221 : Fin 256) i := by
  apply mixed_rows_of_natural directData 221 18 mixed_dimension_code221
  intro j
  fin_cases j
  · exact mixed_row_code221_index000
  · exact mixed_row_code221_index001
  · exact mixed_row_code221_index002
  · exact mixed_row_code221_index003
  · exact mixed_row_code221_index004
  · exact mixed_row_code221_index005
  · exact mixed_row_code221_index006
  · exact mixed_row_code221_index007
  · exact mixed_row_code221_index008
  · exact mixed_row_code221_index009
  · exact mixed_row_code221_index010
  · exact mixed_row_code221_index011
  · exact mixed_row_code221_index012
  · exact mixed_row_code221_index013
  · exact mixed_row_code221_index014
  · exact mixed_row_code221_index015
  · exact mixed_row_code221_index016
  · exact mixed_row_code221_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data
