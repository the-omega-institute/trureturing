/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/RowsPart01
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/RowsPart01.holo_row_code081_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes080Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code081_index000 :
    HoloNaturalRow directData (81 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 81 0 53 (sortPair 0 53) 1
  · change directData.holoMaps[81]!.pairNumbers[0]! = 53
    rw [holo_numbers_code081]
    decide
  · exact row_decode_of_list_query directData 53 (sortPair 0 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 53) 0 0 1 5 81
      masks000 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[81]!.signs[0]! = 1
    rw [holo_signs_code081]
    decide
  · exact Or.inl rfl

theorem holo_row_code081_index001 :
    HoloNaturalRow directData (81 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 81 1 773 (sortPair 12 47) 1
  · change directData.holoMaps[81]!.pairNumbers[1]! = 773
    rw [holo_numbers_code081]
    decide
  · exact row_decode_of_list_query directData 773 (sortPair 12 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 12 47) 0 4 1 1 81
      masks012 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[81]!.signs[1]! = 1
    rw [holo_signs_code081]
    decide
  · exact Or.inl rfl

theorem holo_row_code081_index002 :
    HoloNaturalRow directData (81 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 81 2 828 (sortPair 13 48) 1
  · change directData.holoMaps[81]!.pairNumbers[2]! = 828
    rw [holo_numbers_code081]
    decide
  · exact row_decode_of_list_query directData 828 (sortPair 13 48) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 13 48) 8 4 9 1 81
      masks013 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[81]!.signs[2]! = 1
    rw [holo_signs_code081]
    decide
  · exact Or.inl rfl

theorem holo_row_code081_index003 :
    HoloNaturalRow directData (81 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 81 3 882 (sortPair 14 49) 1
  · change directData.holoMaps[81]!.pairNumbers[3]! = 882
    rw [holo_numbers_code081]
    decide
  · exact row_decode_of_list_query directData 882 (sortPair 14 49) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 49) 8 12 9 9 81
      masks014 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[81]!.signs[3]! = 1
    rw [holo_signs_code081]
    decide
  · exact Or.inl rfl

theorem holo_row_code081_index004 :
    HoloNaturalRow directData (81 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 81 4 935 (sortPair 15 50) 1
  · change directData.holoMaps[81]!.pairNumbers[4]! = 935
    rw [holo_numbers_code081]
    decide
  · exact row_decode_of_list_query directData 935 (sortPair 15 50) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 50) 0 12 1 9 81
      masks015 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[81]!.signs[4]! = 1
    rw [holo_signs_code081]
    decide
  · exact Or.inl rfl

theorem holo_row_code081_index005 :
    HoloNaturalRow directData (81 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 81 5 1275 (sortPair 22 54) 1
  · change directData.holoMaps[81]!.pairNumbers[5]! = 1275
    rw [holo_numbers_code081]
    decide
  · exact row_decode_of_list_query directData 1275 (sortPair 22 54) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 22 54) 2 4 3 1 81
      masks022 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[81]!.signs[5]! = 1
    rw [holo_signs_code081]
    decide
  · exact Or.inl rfl

theorem holo_row_code081_index006 :
    HoloNaturalRow directData (81 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 81 6 1563 (sortPair 29 55) 1
  · change directData.holoMaps[81]!.pairNumbers[6]! = 1563
    rw [holo_numbers_code081]
    decide
  · exact row_decode_of_list_query directData 1563 (sortPair 29 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 29 55) 2 6 3 3 81
      masks029 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[81]!.signs[6]! = 1
    rw [holo_signs_code081]
    decide
  · exact Or.inl rfl

theorem holo_row_code081_index007 :
    HoloNaturalRow directData (81 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 81 7 1802 (sortPair 36 56) 1
  · change directData.holoMaps[81]!.pairNumbers[7]! = 1802
    rw [holo_numbers_code081]
    decide
  · exact row_decode_of_list_query directData 1802 (sortPair 36 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 36 56) 0 6 1 3 81
      masks036 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[81]!.signs[7]! = 1
    rw [holo_signs_code081]
    decide
  · exact Or.inl rfl

theorem holo_row_code081_index008 :
    HoloNaturalRow directData (81 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 81 8 551 (sortPair 8 51) (-1)
  · change directData.holoMaps[81]!.pairNumbers[8]! = 551
    rw [holo_numbers_code081]
    decide
  · exact row_decode_of_list_query directData 551 (sortPair 8 51) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 8 51) 4 4 5 1 81
      masks008 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[81]!.signs[8]! = (-1)
    rw [holo_signs_code081]
    decide
  · exact Or.inr rfl

theorem holo_row_code081_index009 :
    HoloNaturalRow directData (81 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 81 9 310 (sortPair 4 52) (-1)
  · change directData.holoMaps[81]!.pairNumbers[9]! = 310
    rw [holo_numbers_code081]
    decide
  · exact row_decode_of_list_query directData 310 (sortPair 4 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 52) 4 0 5 5 81
      masks004 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[81]!.signs[9]! = (-1)
    rw [holo_signs_code081]
    decide
  · exact Or.inr rfl

theorem holo_row_code081_index010 :
    HoloNaturalRow directData (81 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 81 10 1839 (sortPair 37 63) (-1)
  · change directData.holoMaps[81]!.pairNumbers[10]! = 1839
    rw [holo_numbers_code081]
    decide
  · exact row_decode_of_list_query directData 1839 (sortPair 37 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 37 63) 1 0 0 5 81
      masks037 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[81]!.signs[10]! = (-1)
    rw [holo_signs_code081]
    decide
  · exact Or.inr rfl

theorem holo_row_code081_index011 :
    HoloNaturalRow directData (81 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 81 11 1992 (sortPair 43 57) (-1)
  · change directData.holoMaps[81]!.pairNumbers[11]! = 1992
    rw [holo_numbers_code081]
    decide
  · exact row_decode_of_list_query directData 1992 (sortPair 43 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 43 57) 1 4 0 1 81
      masks043 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[81]!.signs[11]! = (-1)
    rw [holo_signs_code081]
    decide
  · exact Or.inr rfl

theorem holo_row_code081_index012 :
    HoloNaturalRow directData (81 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 81 12 1972 (sortPair 42 61) 1
  · change directData.holoMaps[81]!.pairNumbers[12]! = 1972
    rw [holo_numbers_code081]
    decide
  · exact row_decode_of_list_query directData 1972 (sortPair 42 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 42 61) 5 4 4 1 81
      masks042 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[81]!.signs[12]! = 1
    rw [holo_signs_code081]
    decide
  · exact Or.inl rfl

theorem holo_row_code081_index013 :
    HoloNaturalRow directData (81 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 81 13 1948 (sortPair 41 62) 1
  · change directData.holoMaps[81]!.pairNumbers[13]! = 1948
    rw [holo_numbers_code081]
    decide
  · exact row_decode_of_list_query directData 1948 (sortPair 41 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 41 62) 5 0 4 5 81
      masks041 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[81]!.signs[13]! = 1
    rw [holo_signs_code081]
    decide
  · exact Or.inl rfl

theorem holo_rows_code081 :
    ∀ i : Fin ((holoCoordinates directData).gram 81).dimension,
      HoloRowSound directData (81 : Fin 256) i := by
  apply holo_rows_of_natural directData 81 14 holo_dimension_code081
  intro j
  fin_cases j
  · exact holo_row_code081_index000
  · exact holo_row_code081_index001
  · exact holo_row_code081_index002
  · exact holo_row_code081_index003
  · exact holo_row_code081_index004
  · exact holo_row_code081_index005
  · exact holo_row_code081_index006
  · exact holo_row_code081_index007
  · exact holo_row_code081_index008
  · exact holo_row_code081_index009
  · exact holo_row_code081_index010
  · exact holo_row_code081_index011
  · exact holo_row_code081_index012
  · exact holo_row_code081_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code081_index000 :
    MixedNaturalRow directData (81 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 81 0 53 (0,53) 1
  · change directData.mixedMaps[81]!.pairNumbers[0]! = 53
    rw [mixed_numbers_code081]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (0,53) 0 0 1 5 81
      masks000 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[81]!.signs[0]! = 1
    rw [mixed_signs_code081]
    decide
  · exact Or.inl rfl

theorem mixed_row_code081_index001 :
    MixedNaturalRow directData (81 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 81 1 851 (12,47) 1
  · change directData.mixedMaps[81]!.pairNumbers[1]! = 851
    rw [mixed_numbers_code081]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (12,47) 0 4 1 1 81
      masks012 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[81]!.signs[1]! = 1
    rw [mixed_signs_code081]
    decide
  · exact Or.inl rfl

theorem mixed_row_code081_index002 :
    MixedNaturalRow directData (81 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 81 2 919 (13,48) 1
  · change directData.mixedMaps[81]!.pairNumbers[2]! = 919
    rw [mixed_numbers_code081]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (13,48) 8 4 9 1 81
      masks013 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[81]!.signs[2]! = 1
    rw [mixed_signs_code081]
    decide
  · exact Or.inl rfl

theorem mixed_row_code081_index003 :
    MixedNaturalRow directData (81 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 81 3 987 (14,49) 1
  · change directData.mixedMaps[81]!.pairNumbers[3]! = 987
    rw [mixed_numbers_code081]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (14,49) 8 12 9 9 81
      masks014 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[81]!.signs[3]! = 1
    rw [mixed_signs_code081]
    decide
  · exact Or.inl rfl

theorem mixed_row_code081_index004 :
    MixedNaturalRow directData (81 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 81 4 1055 (15,50) 1
  · change directData.mixedMaps[81]!.pairNumbers[4]! = 1055
    rw [mixed_numbers_code081]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (15,50) 0 12 1 9 81
      masks015 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[81]!.signs[4]! = 1
    rw [mixed_signs_code081]
    decide
  · exact Or.inl rfl

theorem mixed_row_code081_index005 :
    MixedNaturalRow directData (81 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 81 5 1528 (22,54) 1
  · change directData.mixedMaps[81]!.pairNumbers[5]! = 1528
    rw [mixed_numbers_code081]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (22,54) 2 4 3 1 81
      masks022 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[81]!.signs[5]! = 1
    rw [mixed_signs_code081]
    decide
  · exact Or.inl rfl

theorem mixed_row_code081_index006 :
    MixedNaturalRow directData (81 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 81 6 1998 (29,55) 1
  · change directData.mixedMaps[81]!.pairNumbers[6]! = 1998
    rw [mixed_numbers_code081]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (29,55) 2 6 3 3 81
      masks029 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[81]!.signs[6]! = 1
    rw [mixed_signs_code081]
    decide
  · exact Or.inl rfl

theorem mixed_row_code081_index007 :
    MixedNaturalRow directData (81 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 81 7 2468 (36,56) 1
  · change directData.mixedMaps[81]!.pairNumbers[7]! = 2468
    rw [mixed_numbers_code081]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (36,56) 0 6 1 3 81
      masks036 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[81]!.signs[7]! = 1
    rw [mixed_signs_code081]
    decide
  · exact Or.inl rfl

theorem mixed_row_code081_index008 :
    MixedNaturalRow directData (81 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 81 8 587 (8,51) (-1)
  · change directData.mixedMaps[81]!.pairNumbers[8]! = 587
    rw [mixed_numbers_code081]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (8,51) 4 4 5 1 81
      masks008 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[81]!.signs[8]! = (-1)
    rw [mixed_signs_code081]
    decide
  · exact Or.inr rfl

theorem mixed_row_code081_index009 :
    MixedNaturalRow directData (81 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 81 9 320 (4,52) (-1)
  · change directData.mixedMaps[81]!.pairNumbers[9]! = 320
    rw [mixed_numbers_code081]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (4,52) 4 0 5 5 81
      masks004 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[81]!.signs[9]! = (-1)
    rw [mixed_signs_code081]
    decide
  · exact Or.inr rfl

theorem mixed_row_code081_index010 :
    MixedNaturalRow directData (81 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 81 10 3161 (47,12) 1
  · change directData.mixedMaps[81]!.pairNumbers[10]! = 3161
    rw [mixed_numbers_code081]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (47,12) 1 1 0 4 81
      masks047 masks012 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[81]!.signs[10]! = 1
    rw [mixed_signs_code081]
    decide
  · exact Or.inl rfl

theorem mixed_row_code081_index011 :
    MixedNaturalRow directData (81 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 81 11 3229 (48,13) 1
  · change directData.mixedMaps[81]!.pairNumbers[11]! = 3229
    rw [mixed_numbers_code081]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (48,13) 9 1 8 4 81
      masks048 masks013 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[81]!.signs[11]! = 1
    rw [mixed_signs_code081]
    decide
  · exact Or.inl rfl

theorem mixed_row_code081_index012 :
    MixedNaturalRow directData (81 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 81 12 3297 (49,14) 1
  · change directData.mixedMaps[81]!.pairNumbers[12]! = 3297
    rw [mixed_numbers_code081]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (49,14) 9 9 8 12 81
      masks049 masks014 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[81]!.signs[12]! = 1
    rw [mixed_signs_code081]
    decide
  · exact Or.inl rfl

theorem mixed_row_code081_index013 :
    MixedNaturalRow directData (81 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 81 13 3365 (50,15) 1
  · change directData.mixedMaps[81]!.pairNumbers[13]! = 3365
    rw [mixed_numbers_code081]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (50,15) 1 9 0 12 81
      masks050 masks015 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[81]!.signs[13]! = 1
    rw [mixed_signs_code081]
    decide
  · exact Or.inl rfl

theorem mixed_row_code081_index014 :
    MixedNaturalRow directData (81 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 81 14 3640 (54,22) 1
  · change directData.mixedMaps[81]!.pairNumbers[14]! = 3640
    rw [mixed_numbers_code081]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (54,22) 3 1 2 4 81
      masks054 masks022 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[81]!.signs[14]! = 1
    rw [mixed_signs_code081]
    decide
  · exact Or.inl rfl

theorem mixed_row_code081_index015 :
    MixedNaturalRow directData (81 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 81 15 3714 (55,29) 1
  · change directData.mixedMaps[81]!.pairNumbers[15]! = 3714
    rw [mixed_numbers_code081]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (55,29) 3 3 2 6 81
      masks055 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[81]!.signs[15]! = 1
    rw [mixed_signs_code081]
    decide
  · exact Or.inl rfl

theorem mixed_row_code081_index016 :
    MixedNaturalRow directData (81 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 81 16 3788 (56,36) 1
  · change directData.mixedMaps[81]!.pairNumbers[16]! = 3788
    rw [mixed_numbers_code081]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (56,36) 1 3 0 6 81
      masks056 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[81]!.signs[16]! = 1
    rw [mixed_signs_code081]
    decide
  · exact Or.inl rfl

theorem mixed_row_code081_index017 :
    MixedNaturalRow directData (81 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 81 17 3551 (53,0) 1
  · change directData.mixedMaps[81]!.pairNumbers[17]! = 3551
    rw [mixed_numbers_code081]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (53,0) 1 5 0 0 81
      masks053 masks000 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[81]!.signs[17]! = 1
    rw [mixed_signs_code081]
    decide
  · exact Or.inl rfl

theorem mixed_row_code081_index018 :
    MixedNaturalRow directData (81 : Fin 256) 18 := by
  apply mixed_natural_row_of_queries directData 81 18 3488 (52,4) (-1)
  · change directData.mixedMaps[81]!.pairNumbers[18]! = 3488
    rw [mixed_numbers_code081]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (52,4) 5 5 4 0 81
      masks052 masks004 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[81]!.signs[18]! = (-1)
    rw [mixed_signs_code081]
    decide
  · exact Or.inr rfl

theorem mixed_row_code081_index019 :
    MixedNaturalRow directData (81 : Fin 256) 19 := by
  apply mixed_natural_row_of_queries directData 81 19 3425 (51,8) (-1)
  · change directData.mixedMaps[81]!.pairNumbers[19]! = 3425
    rw [mixed_numbers_code081]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (51,8) 5 1 4 4 81
      masks051 masks008 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[81]!.signs[19]! = (-1)
    rw [mixed_signs_code081]
    decide
  · exact Or.inr rfl

theorem mixed_row_code081_index020 :
    MixedNaturalRow directData (81 : Fin 256) 20 := by
  apply mixed_natural_row_of_queries directData 81 20 2542 (37,63) (-1)
  · change directData.mixedMaps[81]!.pairNumbers[20]! = 2542
    rw [mixed_numbers_code081]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (37,63) 1 0 0 5 81
      masks037 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[81]!.signs[20]! = (-1)
    rw [mixed_signs_code081]
    decide
  · exact Or.inr rfl

theorem mixed_row_code081_index021 :
    MixedNaturalRow directData (81 : Fin 256) 21 := by
  apply mixed_natural_row_of_queries directData 81 21 2938 (43,57) (-1)
  · change directData.mixedMaps[81]!.pairNumbers[21]! = 2938
    rw [mixed_numbers_code081]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (43,57) 1 4 0 1 81
      masks043 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[81]!.signs[21]! = (-1)
    rw [mixed_signs_code081]
    decide
  · exact Or.inr rfl

theorem mixed_row_code081_index022 :
    MixedNaturalRow directData (81 : Fin 256) 22 := by
  apply mixed_natural_row_of_queries directData 81 22 2875 (42,61) 1
  · change directData.mixedMaps[81]!.pairNumbers[22]! = 2875
    rw [mixed_numbers_code081]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (42,61) 5 4 4 1 81
      masks042 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[81]!.signs[22]! = 1
    rw [mixed_signs_code081]
    decide
  · exact Or.inl rfl

theorem mixed_row_code081_index023 :
    MixedNaturalRow directData (81 : Fin 256) 23 := by
  apply mixed_natural_row_of_queries directData 81 23 2809 (41,62) 1
  · change directData.mixedMaps[81]!.pairNumbers[23]! = 2809
    rw [mixed_numbers_code081]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (41,62) 5 0 4 5 81
      masks041 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[81]!.signs[23]! = 1
    rw [mixed_signs_code081]
    decide
  · exact Or.inl rfl

theorem mixed_row_code081_index024 :
    MixedNaturalRow directData (81 : Fin 256) 24 := by
  apply mixed_natural_row_of_queries directData 81 24 3862 (57,43) (-1)
  · change directData.mixedMaps[81]!.pairNumbers[24]! = 3862
    rw [mixed_numbers_code081]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (57,43) 0 1 1 4 81
      masks057 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[81]!.signs[24]! = (-1)
    rw [mixed_signs_code081]
    decide
  · exact Or.inr rfl

theorem mixed_row_code081_index025 :
    MixedNaturalRow directData (81 : Fin 256) 25 := by
  apply mixed_natural_row_of_queries directData 81 25 4258 (63,37) (-1)
  · change directData.mixedMaps[81]!.pairNumbers[25]! = 4258
    rw [mixed_numbers_code081]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (63,37) 0 5 1 0 81
      masks063 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[81]!.signs[25]! = (-1)
    rw [mixed_signs_code081]
    decide
  · exact Or.inr rfl

theorem mixed_row_code081_index026 :
    MixedNaturalRow directData (81 : Fin 256) 26 := by
  apply mixed_natural_row_of_queries directData 81 26 4195 (62,41) 1
  · change directData.mixedMaps[81]!.pairNumbers[26]! = 4195
    rw [mixed_numbers_code081]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (62,41) 4 5 5 0 81
      masks062 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[81]!.signs[26]! = 1
    rw [mixed_signs_code081]
    decide
  · exact Or.inl rfl

theorem mixed_row_code081_index027 :
    MixedNaturalRow directData (81 : Fin 256) 27 := by
  apply mixed_natural_row_of_queries directData 81 27 4129 (61,42) 1
  · change directData.mixedMaps[81]!.pairNumbers[27]! = 4129
    rw [mixed_numbers_code081]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (61,42) 4 1 5 4 81
      masks061 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[81]!.signs[27]! = 1
    rw [mixed_signs_code081]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code081 :
    ∀ i : Fin ((mixedCoordinates directData).gram 81).dimension,
      MixedRowSound directData (81 : Fin 256) i := by
  apply mixed_rows_of_natural directData 81 28 mixed_dimension_code081
  intro j
  fin_cases j
  · exact mixed_row_code081_index000
  · exact mixed_row_code081_index001
  · exact mixed_row_code081_index002
  · exact mixed_row_code081_index003
  · exact mixed_row_code081_index004
  · exact mixed_row_code081_index005
  · exact mixed_row_code081_index006
  · exact mixed_row_code081_index007
  · exact mixed_row_code081_index008
  · exact mixed_row_code081_index009
  · exact mixed_row_code081_index010
  · exact mixed_row_code081_index011
  · exact mixed_row_code081_index012
  · exact mixed_row_code081_index013
  · exact mixed_row_code081_index014
  · exact mixed_row_code081_index015
  · exact mixed_row_code081_index016
  · exact mixed_row_code081_index017
  · exact mixed_row_code081_index018
  · exact mixed_row_code081_index019
  · exact mixed_row_code081_index020
  · exact mixed_row_code081_index021
  · exact mixed_row_code081_index022
  · exact mixed_row_code081_index023
  · exact mixed_row_code081_index024
  · exact mixed_row_code081_index025
  · exact mixed_row_code081_index026
  · exact mixed_row_code081_index027

end PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data
