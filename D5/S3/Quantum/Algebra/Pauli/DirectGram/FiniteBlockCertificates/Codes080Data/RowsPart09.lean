/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/RowsPart09
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/RowsPart09.holo_row_code089_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes080Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code089_index000 :
    HoloNaturalRow directData (89 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 89 0 119 (sortPair 1 53) 1
  · change directData.holoMaps[89]!.pairNumbers[0]! = 119
    rw [holo_numbers_code089]
    decide
  · exact row_decode_of_list_query directData 119 (sortPair 1 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 53) 8 0 1 5 89
      masks001 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[89]!.signs[0]! = 1
    rw [holo_signs_code089]
    decide
  · exact Or.inl rfl

theorem holo_row_code089_index001 :
    HoloNaturalRow directData (89 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 89 1 774 (sortPair 12 48) 1
  · change directData.holoMaps[89]!.pairNumbers[1]! = 774
    rw [holo_numbers_code089]
    decide
  · exact row_decode_of_list_query directData 774 (sortPair 12 48) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 12 48) 0 4 9 1 89
      masks012 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[89]!.signs[1]! = 1
    rw [holo_signs_code089]
    decide
  · exact Or.inl rfl

theorem holo_row_code089_index002 :
    HoloNaturalRow directData (89 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 89 2 827 (sortPair 13 47) 1
  · change directData.holoMaps[89]!.pairNumbers[2]! = 827
    rw [holo_numbers_code089]
    decide
  · exact row_decode_of_list_query directData 827 (sortPair 13 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 13 47) 8 4 1 1 89
      masks013 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[89]!.signs[2]! = 1
    rw [holo_signs_code089]
    decide
  · exact Or.inl rfl

theorem holo_row_code089_index003 :
    HoloNaturalRow directData (89 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 89 3 883 (sortPair 14 50) 1
  · change directData.holoMaps[89]!.pairNumbers[3]! = 883
    rw [holo_numbers_code089]
    decide
  · exact row_decode_of_list_query directData 883 (sortPair 14 50) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 50) 8 12 1 9 89
      masks014 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[89]!.signs[3]! = 1
    rw [holo_signs_code089]
    decide
  · exact Or.inl rfl

theorem holo_row_code089_index004 :
    HoloNaturalRow directData (89 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 89 4 934 (sortPair 15 49) 1
  · change directData.holoMaps[89]!.pairNumbers[4]! = 934
    rw [holo_numbers_code089]
    decide
  · exact row_decode_of_list_query directData 934 (sortPair 15 49) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 49) 0 12 9 9 89
      masks015 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[89]!.signs[4]! = 1
    rw [holo_signs_code089]
    decide
  · exact Or.inl rfl

theorem holo_row_code089_index005 :
    HoloNaturalRow directData (89 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 89 5 609 (sortPair 9 51) (-1)
  · change directData.holoMaps[89]!.pairNumbers[5]! = 609
    rw [holo_numbers_code089]
    decide
  · exact row_decode_of_list_query directData 609 (sortPair 9 51) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 9 51) 12 4 5 1 89
      masks009 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[89]!.signs[5]! = (-1)
    rw [holo_signs_code089]
    decide
  · exact Or.inr rfl

theorem holo_row_code089_index006 :
    HoloNaturalRow directData (89 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 89 6 372 (sortPair 5 52) (-1)
  · change directData.holoMaps[89]!.pairNumbers[6]! = 372
    rw [holo_numbers_code089]
    decide
  · exact row_decode_of_list_query directData 372 (sortPair 5 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 52) 12 0 5 5 89
      masks005 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[89]!.signs[6]! = (-1)
    rw [holo_signs_code089]
    decide
  · exact Or.inr rfl

theorem holo_row_code089_index007 :
    HoloNaturalRow directData (89 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 89 7 1868 (sortPair 38 63) (-1)
  · change directData.holoMaps[89]!.pairNumbers[7]! = 1868
    rw [holo_numbers_code089]
    decide
  · exact row_decode_of_list_query directData 1868 (sortPair 38 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 38 63) 9 0 0 5 89
      masks038 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[89]!.signs[7]! = (-1)
    rw [holo_signs_code089]
    decide
  · exact Or.inr rfl

theorem holo_row_code089_index008 :
    HoloNaturalRow directData (89 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 89 8 1993 (sortPair 43 58) (-1)
  · change directData.holoMaps[89]!.pairNumbers[8]! = 1993
    rw [holo_numbers_code089]
    decide
  · exact row_decode_of_list_query directData 1993 (sortPair 43 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 43 58) 1 4 8 1 89
      masks043 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[89]!.signs[8]! = (-1)
    rw [holo_signs_code089]
    decide
  · exact Or.inr rfl

theorem holo_rows_code089 :
    ∀ i : Fin ((holoCoordinates directData).gram 89).dimension,
      HoloRowSound directData (89 : Fin 256) i := by
  apply holo_rows_of_natural directData 89 9 holo_dimension_code089
  intro j
  fin_cases j
  · exact holo_row_code089_index000
  · exact holo_row_code089_index001
  · exact holo_row_code089_index002
  · exact holo_row_code089_index003
  · exact holo_row_code089_index004
  · exact holo_row_code089_index005
  · exact holo_row_code089_index006
  · exact holo_row_code089_index007
  · exact holo_row_code089_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code089_index000 :
    MixedNaturalRow directData (89 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 89 0 120 (1,53) 1
  · change directData.mixedMaps[89]!.pairNumbers[0]! = 120
    rw [mixed_numbers_code089]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (1,53) 8 0 1 5 89
      masks001 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[89]!.signs[0]! = 1
    rw [mixed_signs_code089]
    decide
  · exact Or.inl rfl

theorem mixed_row_code089_index001 :
    MixedNaturalRow directData (89 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 89 1 852 (12,48) 1
  · change directData.mixedMaps[89]!.pairNumbers[1]! = 852
    rw [mixed_numbers_code089]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (12,48) 0 4 9 1 89
      masks012 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[89]!.signs[1]! = 1
    rw [mixed_signs_code089]
    decide
  · exact Or.inl rfl

theorem mixed_row_code089_index002 :
    MixedNaturalRow directData (89 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 89 2 918 (13,47) 1
  · change directData.mixedMaps[89]!.pairNumbers[2]! = 918
    rw [mixed_numbers_code089]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (13,47) 8 4 1 1 89
      masks013 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[89]!.signs[2]! = 1
    rw [mixed_signs_code089]
    decide
  · exact Or.inl rfl

theorem mixed_row_code089_index003 :
    MixedNaturalRow directData (89 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 89 3 988 (14,50) 1
  · change directData.mixedMaps[89]!.pairNumbers[3]! = 988
    rw [mixed_numbers_code089]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (14,50) 8 12 1 9 89
      masks014 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[89]!.signs[3]! = 1
    rw [mixed_signs_code089]
    decide
  · exact Or.inl rfl

theorem mixed_row_code089_index004 :
    MixedNaturalRow directData (89 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 89 4 1054 (15,49) 1
  · change directData.mixedMaps[89]!.pairNumbers[4]! = 1054
    rw [mixed_numbers_code089]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (15,49) 0 12 9 9 89
      masks015 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[89]!.signs[4]! = 1
    rw [mixed_signs_code089]
    decide
  · exact Or.inl rfl

theorem mixed_row_code089_index005 :
    MixedNaturalRow directData (89 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 89 5 654 (9,51) (-1)
  · change directData.mixedMaps[89]!.pairNumbers[5]! = 654
    rw [mixed_numbers_code089]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (9,51) 12 4 5 1 89
      masks009 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[89]!.signs[5]! = (-1)
    rw [mixed_signs_code089]
    decide
  · exact Or.inr rfl

theorem mixed_row_code089_index006 :
    MixedNaturalRow directData (89 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 89 6 387 (5,52) (-1)
  · change directData.mixedMaps[89]!.pairNumbers[6]! = 387
    rw [mixed_numbers_code089]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (5,52) 12 0 5 5 89
      masks005 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[89]!.signs[6]! = (-1)
    rw [mixed_signs_code089]
    decide
  · exact Or.inr rfl

theorem mixed_row_code089_index007 :
    MixedNaturalRow directData (89 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 89 7 3162 (47,13) 1
  · change directData.mixedMaps[89]!.pairNumbers[7]! = 3162
    rw [mixed_numbers_code089]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (47,13) 1 1 8 4 89
      masks047 masks013 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[89]!.signs[7]! = 1
    rw [mixed_signs_code089]
    decide
  · exact Or.inl rfl

theorem mixed_row_code089_index008 :
    MixedNaturalRow directData (89 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 89 8 3228 (48,12) 1
  · change directData.mixedMaps[89]!.pairNumbers[8]! = 3228
    rw [mixed_numbers_code089]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (48,12) 9 1 0 4 89
      masks048 masks012 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[89]!.signs[8]! = 1
    rw [mixed_signs_code089]
    decide
  · exact Or.inl rfl

theorem mixed_row_code089_index009 :
    MixedNaturalRow directData (89 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 89 9 3298 (49,15) 1
  · change directData.mixedMaps[89]!.pairNumbers[9]! = 3298
    rw [mixed_numbers_code089]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (49,15) 9 9 0 12 89
      masks049 masks015 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[89]!.signs[9]! = 1
    rw [mixed_signs_code089]
    decide
  · exact Or.inl rfl

theorem mixed_row_code089_index010 :
    MixedNaturalRow directData (89 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 89 10 3364 (50,14) 1
  · change directData.mixedMaps[89]!.pairNumbers[10]! = 3364
    rw [mixed_numbers_code089]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (50,14) 1 9 8 12 89
      masks050 masks014 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[89]!.signs[10]! = 1
    rw [mixed_signs_code089]
    decide
  · exact Or.inl rfl

theorem mixed_row_code089_index011 :
    MixedNaturalRow directData (89 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 89 11 3552 (53,1) 1
  · change directData.mixedMaps[89]!.pairNumbers[11]! = 3552
    rw [mixed_numbers_code089]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (53,1) 1 5 8 0 89
      masks053 masks001 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[89]!.signs[11]! = 1
    rw [mixed_signs_code089]
    decide
  · exact Or.inl rfl

theorem mixed_row_code089_index012 :
    MixedNaturalRow directData (89 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 89 12 3489 (52,5) (-1)
  · change directData.mixedMaps[89]!.pairNumbers[12]! = 3489
    rw [mixed_numbers_code089]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (52,5) 5 5 12 0 89
      masks052 masks005 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[89]!.signs[12]! = (-1)
    rw [mixed_signs_code089]
    decide
  · exact Or.inr rfl

theorem mixed_row_code089_index013 :
    MixedNaturalRow directData (89 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 89 13 3426 (51,9) (-1)
  · change directData.mixedMaps[89]!.pairNumbers[13]! = 3426
    rw [mixed_numbers_code089]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (51,9) 5 1 12 4 89
      masks051 masks009 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[89]!.signs[13]! = (-1)
    rw [mixed_signs_code089]
    decide
  · exact Or.inr rfl

theorem mixed_row_code089_index014 :
    MixedNaturalRow directData (89 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 89 14 2609 (38,63) (-1)
  · change directData.mixedMaps[89]!.pairNumbers[14]! = 2609
    rw [mixed_numbers_code089]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (38,63) 9 0 0 5 89
      masks038 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[89]!.signs[14]! = (-1)
    rw [mixed_signs_code089]
    decide
  · exact Or.inr rfl

theorem mixed_row_code089_index015 :
    MixedNaturalRow directData (89 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 89 15 2939 (43,58) (-1)
  · change directData.mixedMaps[89]!.pairNumbers[15]! = 2939
    rw [mixed_numbers_code089]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (43,58) 1 4 8 1 89
      masks043 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[89]!.signs[15]! = (-1)
    rw [mixed_signs_code089]
    decide
  · exact Or.inr rfl

theorem mixed_row_code089_index016 :
    MixedNaturalRow directData (89 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 89 16 3929 (58,43) (-1)
  · change directData.mixedMaps[89]!.pairNumbers[16]! = 3929
    rw [mixed_numbers_code089]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (58,43) 8 1 1 4 89
      masks058 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[89]!.signs[16]! = (-1)
    rw [mixed_signs_code089]
    decide
  · exact Or.inr rfl

theorem mixed_row_code089_index017 :
    MixedNaturalRow directData (89 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 89 17 4259 (63,38) (-1)
  · change directData.mixedMaps[89]!.pairNumbers[17]! = 4259
    rw [mixed_numbers_code089]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (63,38) 0 5 9 0 89
      masks063 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[89]!.signs[17]! = (-1)
    rw [mixed_signs_code089]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code089 :
    ∀ i : Fin ((mixedCoordinates directData).gram 89).dimension,
      MixedRowSound directData (89 : Fin 256) i := by
  apply mixed_rows_of_natural directData 89 18 mixed_dimension_code089
  intro j
  fin_cases j
  · exact mixed_row_code089_index000
  · exact mixed_row_code089_index001
  · exact mixed_row_code089_index002
  · exact mixed_row_code089_index003
  · exact mixed_row_code089_index004
  · exact mixed_row_code089_index005
  · exact mixed_row_code089_index006
  · exact mixed_row_code089_index007
  · exact mixed_row_code089_index008
  · exact mixed_row_code089_index009
  · exact mixed_row_code089_index010
  · exact mixed_row_code089_index011
  · exact mixed_row_code089_index012
  · exact mixed_row_code089_index013
  · exact mixed_row_code089_index014
  · exact mixed_row_code089_index015
  · exact mixed_row_code089_index016
  · exact mixed_row_code089_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data
