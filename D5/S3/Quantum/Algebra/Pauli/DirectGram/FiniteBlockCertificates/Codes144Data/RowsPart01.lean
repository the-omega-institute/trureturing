/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/RowsPart01
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/RowsPart01.holo_row_code145_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes144Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code145_index000 :
    HoloNaturalRow directData (145 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 145 0 50 (sortPair 0 50) 1
  · change directData.holoMaps[145]!.pairNumbers[0]! = 50
    rw [holo_numbers_code145]
    decide
  · exact row_decode_of_list_query directData 50 (sortPair 0 50) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 50) 0 0 1 9 145
      masks000 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[145]!.signs[0]! = 1
    rw [holo_signs_code145]
    decide
  · exact Or.inl rfl

theorem holo_row_code145_index001 :
    HoloNaturalRow directData (145 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 145 1 242 (sortPair 3 47) 1
  · change directData.holoMaps[145]!.pairNumbers[1]! = 242
    rw [holo_numbers_code145]
    decide
  · exact row_decode_of_list_query directData 242 (sortPair 3 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 47) 0 8 1 1 145
      masks003 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[145]!.signs[1]! = 1
    rw [holo_signs_code145]
    decide
  · exact Or.inl rfl

theorem holo_row_code145_index002 :
    HoloNaturalRow directData (145 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 145 2 492 (sortPair 7 51) 1
  · change directData.holoMaps[145]!.pairNumbers[2]! = 492
    rw [holo_numbers_code145]
    decide
  · exact row_decode_of_list_query directData 492 (sortPair 7 51) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 51) 4 8 5 1 145
      masks007 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[145]!.signs[2]! = 1
    rw [holo_signs_code145]
    decide
  · exact Or.inl rfl

theorem holo_row_code145_index003 :
    HoloNaturalRow directData (145 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 145 3 723 (sortPair 11 52) 1
  · change directData.holoMaps[145]!.pairNumbers[3]! = 723
    rw [holo_numbers_code145]
    decide
  · exact row_decode_of_list_query directData 723 (sortPair 11 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 52) 4 12 5 5 145
      masks011 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[145]!.signs[3]! = 1
    rw [holo_signs_code145]
    decide
  · exact Or.inl rfl

theorem holo_row_code145_index004 :
    HoloNaturalRow directData (145 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 145 4 938 (sortPair 15 53) 1
  · change directData.holoMaps[145]!.pairNumbers[4]! = 938
    rw [holo_numbers_code145]
    decide
  · exact row_decode_of_list_query directData 938 (sortPair 15 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 53) 0 12 1 5 145
      masks015 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[145]!.signs[4]! = 1
    rw [holo_signs_code145]
    decide
  · exact Or.inl rfl

theorem holo_row_code145_index005 :
    HoloNaturalRow directData (145 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 145 5 1137 (sortPair 19 54) 1
  · change directData.holoMaps[145]!.pairNumbers[5]! = 1137
    rw [holo_numbers_code145]
    decide
  · exact row_decode_of_list_query directData 1137 (sortPair 19 54) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 19 54) 2 8 3 1 145
      masks019 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[145]!.signs[5]! = 1
    rw [holo_signs_code145]
    decide
  · exact Or.inl rfl

theorem holo_row_code145_index006 :
    HoloNaturalRow directData (145 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 145 6 1446 (sortPair 26 55) 1
  · change directData.holoMaps[145]!.pairNumbers[6]! = 1446
    rw [holo_numbers_code145]
    decide
  · exact row_decode_of_list_query directData 1446 (sortPair 26 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 26 55) 2 10 3 3 145
      masks026 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[145]!.signs[6]! = 1
    rw [holo_signs_code145]
    decide
  · exact Or.inl rfl

theorem holo_row_code145_index007 :
    HoloNaturalRow directData (145 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 145 7 1706 (sortPair 33 56) 1
  · change directData.holoMaps[145]!.pairNumbers[7]! = 1706
    rw [holo_numbers_code145]
    decide
  · exact row_decode_of_list_query directData 1706 (sortPair 33 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 33 56) 0 10 1 3 145
      masks033 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[145]!.signs[7]! = 1
    rw [holo_signs_code145]
    decide
  · exact Or.inl rfl

theorem holo_row_code145_index008 :
    HoloNaturalRow directData (145 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 145 8 179 (sortPair 2 48) (-1)
  · change directData.holoMaps[145]!.pairNumbers[8]! = 179
    rw [holo_numbers_code145]
    decide
  · exact row_decode_of_list_query directData 179 (sortPair 2 48) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 48) 8 8 9 1 145
      masks002 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[145]!.signs[8]! = (-1)
    rw [holo_signs_code145]
    decide
  · exact Or.inr rfl

theorem holo_row_code145_index009 :
    HoloNaturalRow directData (145 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 145 9 115 (sortPair 1 49) (-1)
  · change directData.holoMaps[145]!.pairNumbers[9]! = 115
    rw [holo_numbers_code145]
    decide
  · exact row_decode_of_list_query directData 115 (sortPair 1 49) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 49) 8 0 9 9 145
      masks001 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[145]!.signs[9]! = (-1)
    rw [holo_signs_code145]
    decide
  · exact Or.inr rfl

theorem holo_row_code145_index010 :
    HoloNaturalRow directData (145 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 145 10 1836 (sortPair 37 60) (-1)
  · change directData.holoMaps[145]!.pairNumbers[10]! = 1836
    rw [holo_numbers_code145]
    decide
  · exact row_decode_of_list_query directData 1836 (sortPair 37 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 37 60) 1 0 0 9 145
      masks037 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[145]!.signs[10]! = (-1)
    rw [holo_signs_code145]
    decide
  · exact Or.inr rfl

theorem holo_row_code145_index011 :
    HoloNaturalRow directData (145 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 145 11 1917 (sortPair 40 57) (-1)
  · change directData.holoMaps[145]!.pairNumbers[11]! = 1917
    rw [holo_numbers_code145]
    decide
  · exact row_decode_of_list_query directData 1917 (sortPair 40 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 40 57) 1 8 0 1 145
      masks040 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[145]!.signs[11]! = (-1)
    rw [holo_signs_code145]
    decide
  · exact Or.inr rfl

theorem holo_row_code145_index012 :
    HoloNaturalRow directData (145 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 145 12 1891 (sortPair 39 58) 1
  · change directData.holoMaps[145]!.pairNumbers[12]! = 1891
    rw [holo_numbers_code145]
    decide
  · exact row_decode_of_list_query directData 1891 (sortPair 39 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 39 58) 9 8 8 1 145
      masks039 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[145]!.signs[12]! = 1
    rw [holo_signs_code145]
    decide
  · exact Or.inl rfl

theorem holo_row_code145_index013 :
    HoloNaturalRow directData (145 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 145 13 1864 (sortPair 38 59) 1
  · change directData.holoMaps[145]!.pairNumbers[13]! = 1864
    rw [holo_numbers_code145]
    decide
  · exact row_decode_of_list_query directData 1864 (sortPair 38 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 38 59) 9 0 8 9 145
      masks038 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[145]!.signs[13]! = 1
    rw [holo_signs_code145]
    decide
  · exact Or.inl rfl

theorem holo_rows_code145 :
    ∀ i : Fin ((holoCoordinates directData).gram 145).dimension,
      HoloRowSound directData (145 : Fin 256) i := by
  apply holo_rows_of_natural directData 145 14 holo_dimension_code145
  intro j
  fin_cases j
  · exact holo_row_code145_index000
  · exact holo_row_code145_index001
  · exact holo_row_code145_index002
  · exact holo_row_code145_index003
  · exact holo_row_code145_index004
  · exact holo_row_code145_index005
  · exact holo_row_code145_index006
  · exact holo_row_code145_index007
  · exact holo_row_code145_index008
  · exact holo_row_code145_index009
  · exact holo_row_code145_index010
  · exact holo_row_code145_index011
  · exact holo_row_code145_index012
  · exact holo_row_code145_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code145_index000 :
    MixedNaturalRow directData (145 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 145 0 50 (0,50) 1
  · change directData.mixedMaps[145]!.pairNumbers[0]! = 50
    rw [mixed_numbers_code145]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (0,50) 0 0 1 9 145
      masks000 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[145]!.signs[0]! = 1
    rw [mixed_signs_code145]
    decide
  · exact Or.inl rfl

theorem mixed_row_code145_index001 :
    MixedNaturalRow directData (145 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 145 1 248 (3,47) 1
  · change directData.mixedMaps[145]!.pairNumbers[1]! = 248
    rw [mixed_numbers_code145]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (3,47) 0 8 1 1 145
      masks003 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[145]!.signs[1]! = 1
    rw [mixed_signs_code145]
    decide
  · exact Or.inl rfl

theorem mixed_row_code145_index002 :
    MixedNaturalRow directData (145 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 145 2 520 (7,51) 1
  · change directData.mixedMaps[145]!.pairNumbers[2]! = 520
    rw [mixed_numbers_code145]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (7,51) 4 8 5 1 145
      masks007 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[145]!.signs[2]! = 1
    rw [mixed_signs_code145]
    decide
  · exact Or.inl rfl

theorem mixed_row_code145_index003 :
    MixedNaturalRow directData (145 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 145 3 789 (11,52) 1
  · change directData.mixedMaps[145]!.pairNumbers[3]! = 789
    rw [mixed_numbers_code145]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (11,52) 4 12 5 5 145
      masks011 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[145]!.signs[3]! = 1
    rw [mixed_signs_code145]
    decide
  · exact Or.inl rfl

theorem mixed_row_code145_index004 :
    MixedNaturalRow directData (145 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 145 4 1058 (15,53) 1
  · change directData.mixedMaps[145]!.pairNumbers[4]! = 1058
    rw [mixed_numbers_code145]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (15,53) 0 12 1 5 145
      masks015 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[145]!.signs[4]! = 1
    rw [mixed_signs_code145]
    decide
  · exact Or.inl rfl

theorem mixed_row_code145_index005 :
    MixedNaturalRow directData (145 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 145 5 1327 (19,54) 1
  · change directData.mixedMaps[145]!.pairNumbers[5]! = 1327
    rw [mixed_numbers_code145]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (19,54) 2 8 3 1 145
      masks019 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[145]!.signs[5]! = 1
    rw [mixed_signs_code145]
    decide
  · exact Or.inl rfl

theorem mixed_row_code145_index006 :
    MixedNaturalRow directData (145 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 145 6 1797 (26,55) 1
  · change directData.mixedMaps[145]!.pairNumbers[6]! = 1797
    rw [mixed_numbers_code145]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (26,55) 2 10 3 3 145
      masks026 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[145]!.signs[6]! = 1
    rw [mixed_signs_code145]
    decide
  · exact Or.inl rfl

theorem mixed_row_code145_index007 :
    MixedNaturalRow directData (145 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 145 7 2267 (33,56) 1
  · change directData.mixedMaps[145]!.pairNumbers[7]! = 2267
    rw [mixed_numbers_code145]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (33,56) 0 10 1 3 145
      masks033 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[145]!.signs[7]! = 1
    rw [mixed_signs_code145]
    decide
  · exact Or.inl rfl

theorem mixed_row_code145_index008 :
    MixedNaturalRow directData (145 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 145 8 182 (2,48) (-1)
  · change directData.mixedMaps[145]!.pairNumbers[8]! = 182
    rw [mixed_numbers_code145]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (2,48) 8 8 9 1 145
      masks002 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[145]!.signs[8]! = (-1)
    rw [mixed_signs_code145]
    decide
  · exact Or.inr rfl

theorem mixed_row_code145_index009 :
    MixedNaturalRow directData (145 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 145 9 116 (1,49) (-1)
  · change directData.mixedMaps[145]!.pairNumbers[9]! = 116
    rw [mixed_numbers_code145]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (1,49) 8 0 9 9 145
      masks001 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[145]!.signs[9]! = (-1)
    rw [mixed_signs_code145]
    decide
  · exact Or.inr rfl

theorem mixed_row_code145_index010 :
    MixedNaturalRow directData (145 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 145 10 3152 (47,3) 1
  · change directData.mixedMaps[145]!.pairNumbers[10]! = 3152
    rw [mixed_numbers_code145]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (47,3) 1 1 0 8 145
      masks047 masks003 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[145]!.signs[10]! = 1
    rw [mixed_signs_code145]
    decide
  · exact Or.inl rfl

theorem mixed_row_code145_index011 :
    MixedNaturalRow directData (145 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 145 11 3424 (51,7) 1
  · change directData.mixedMaps[145]!.pairNumbers[11]! = 3424
    rw [mixed_numbers_code145]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (51,7) 5 1 4 8 145
      masks051 masks007 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[145]!.signs[11]! = 1
    rw [mixed_signs_code145]
    decide
  · exact Or.inl rfl

theorem mixed_row_code145_index012 :
    MixedNaturalRow directData (145 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 145 12 3495 (52,11) 1
  · change directData.mixedMaps[145]!.pairNumbers[12]! = 3495
    rw [mixed_numbers_code145]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (52,11) 5 5 4 12 145
      masks052 masks011 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[145]!.signs[12]! = 1
    rw [mixed_signs_code145]
    decide
  · exact Or.inl rfl

theorem mixed_row_code145_index013 :
    MixedNaturalRow directData (145 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 145 13 3566 (53,15) 1
  · change directData.mixedMaps[145]!.pairNumbers[13]! = 3566
    rw [mixed_numbers_code145]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (53,15) 1 5 0 12 145
      masks053 masks015 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[145]!.signs[13]! = 1
    rw [mixed_signs_code145]
    decide
  · exact Or.inl rfl

theorem mixed_row_code145_index014 :
    MixedNaturalRow directData (145 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 145 14 3637 (54,19) 1
  · change directData.mixedMaps[145]!.pairNumbers[14]! = 3637
    rw [mixed_numbers_code145]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (54,19) 3 1 2 8 145
      masks054 masks019 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[145]!.signs[14]! = 1
    rw [mixed_signs_code145]
    decide
  · exact Or.inl rfl

theorem mixed_row_code145_index015 :
    MixedNaturalRow directData (145 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 145 15 3711 (55,26) 1
  · change directData.mixedMaps[145]!.pairNumbers[15]! = 3711
    rw [mixed_numbers_code145]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (55,26) 3 3 2 10 145
      masks055 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[145]!.signs[15]! = 1
    rw [mixed_signs_code145]
    decide
  · exact Or.inl rfl

theorem mixed_row_code145_index016 :
    MixedNaturalRow directData (145 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 145 16 3785 (56,33) 1
  · change directData.mixedMaps[145]!.pairNumbers[16]! = 3785
    rw [mixed_numbers_code145]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (56,33) 1 3 0 10 145
      masks056 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[145]!.signs[16]! = 1
    rw [mixed_signs_code145]
    decide
  · exact Or.inl rfl

theorem mixed_row_code145_index017 :
    MixedNaturalRow directData (145 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 145 17 3350 (50,0) 1
  · change directData.mixedMaps[145]!.pairNumbers[17]! = 3350
    rw [mixed_numbers_code145]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (50,0) 1 9 0 0 145
      masks050 masks000 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[145]!.signs[17]! = 1
    rw [mixed_signs_code145]
    decide
  · exact Or.inl rfl

theorem mixed_row_code145_index018 :
    MixedNaturalRow directData (145 : Fin 256) 18 := by
  apply mixed_natural_row_of_queries directData 145 18 3284 (49,1) (-1)
  · change directData.mixedMaps[145]!.pairNumbers[18]! = 3284
    rw [mixed_numbers_code145]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (49,1) 9 9 8 0 145
      masks049 masks001 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[145]!.signs[18]! = (-1)
    rw [mixed_signs_code145]
    decide
  · exact Or.inr rfl

theorem mixed_row_code145_index019 :
    MixedNaturalRow directData (145 : Fin 256) 19 := by
  apply mixed_natural_row_of_queries directData 145 19 3218 (48,2) (-1)
  · change directData.mixedMaps[145]!.pairNumbers[19]! = 3218
    rw [mixed_numbers_code145]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (48,2) 9 1 8 8 145
      masks048 masks002 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[145]!.signs[19]! = (-1)
    rw [mixed_signs_code145]
    decide
  · exact Or.inr rfl

theorem mixed_row_code145_index020 :
    MixedNaturalRow directData (145 : Fin 256) 20 := by
  apply mixed_natural_row_of_queries directData 145 20 2539 (37,60) (-1)
  · change directData.mixedMaps[145]!.pairNumbers[20]! = 2539
    rw [mixed_numbers_code145]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (37,60) 1 0 0 9 145
      masks037 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[145]!.signs[20]! = (-1)
    rw [mixed_signs_code145]
    decide
  · exact Or.inr rfl

theorem mixed_row_code145_index021 :
    MixedNaturalRow directData (145 : Fin 256) 21 := by
  apply mixed_natural_row_of_queries directData 145 21 2737 (40,57) (-1)
  · change directData.mixedMaps[145]!.pairNumbers[21]! = 2737
    rw [mixed_numbers_code145]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (40,57) 1 8 0 1 145
      masks040 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[145]!.signs[21]! = (-1)
    rw [mixed_signs_code145]
    decide
  · exact Or.inr rfl

theorem mixed_row_code145_index022 :
    MixedNaturalRow directData (145 : Fin 256) 22 := by
  apply mixed_natural_row_of_queries directData 145 22 2671 (39,58) 1
  · change directData.mixedMaps[145]!.pairNumbers[22]! = 2671
    rw [mixed_numbers_code145]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (39,58) 9 8 8 1 145
      masks039 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[145]!.signs[22]! = 1
    rw [mixed_signs_code145]
    decide
  · exact Or.inl rfl

theorem mixed_row_code145_index023 :
    MixedNaturalRow directData (145 : Fin 256) 23 := by
  apply mixed_natural_row_of_queries directData 145 23 2605 (38,59) 1
  · change directData.mixedMaps[145]!.pairNumbers[23]! = 2605
    rw [mixed_numbers_code145]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (38,59) 9 0 8 9 145
      masks038 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[145]!.signs[23]! = 1
    rw [mixed_signs_code145]
    decide
  · exact Or.inl rfl

theorem mixed_row_code145_index024 :
    MixedNaturalRow directData (145 : Fin 256) 24 := by
  apply mixed_natural_row_of_queries directData 145 24 3859 (57,40) (-1)
  · change directData.mixedMaps[145]!.pairNumbers[24]! = 3859
    rw [mixed_numbers_code145]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (57,40) 0 1 1 8 145
      masks057 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[145]!.signs[24]! = (-1)
    rw [mixed_signs_code145]
    decide
  · exact Or.inr rfl

theorem mixed_row_code145_index025 :
    MixedNaturalRow directData (145 : Fin 256) 25 := by
  apply mixed_natural_row_of_queries directData 145 25 4057 (60,37) (-1)
  · change directData.mixedMaps[145]!.pairNumbers[25]! = 4057
    rw [mixed_numbers_code145]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (60,37) 0 9 1 0 145
      masks060 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[145]!.signs[25]! = (-1)
    rw [mixed_signs_code145]
    decide
  · exact Or.inr rfl

theorem mixed_row_code145_index026 :
    MixedNaturalRow directData (145 : Fin 256) 26 := by
  apply mixed_natural_row_of_queries directData 145 26 3991 (59,38) 1
  · change directData.mixedMaps[145]!.pairNumbers[26]! = 3991
    rw [mixed_numbers_code145]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (59,38) 8 9 9 0 145
      masks059 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[145]!.signs[26]! = 1
    rw [mixed_signs_code145]
    decide
  · exact Or.inl rfl

theorem mixed_row_code145_index027 :
    MixedNaturalRow directData (145 : Fin 256) 27 := by
  apply mixed_natural_row_of_queries directData 145 27 3925 (58,39) 1
  · change directData.mixedMaps[145]!.pairNumbers[27]! = 3925
    rw [mixed_numbers_code145]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (58,39) 8 1 9 8 145
      masks058 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[145]!.signs[27]! = 1
    rw [mixed_signs_code145]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code145 :
    ∀ i : Fin ((mixedCoordinates directData).gram 145).dimension,
      MixedRowSound directData (145 : Fin 256) i := by
  apply mixed_rows_of_natural directData 145 28 mixed_dimension_code145
  intro j
  fin_cases j
  · exact mixed_row_code145_index000
  · exact mixed_row_code145_index001
  · exact mixed_row_code145_index002
  · exact mixed_row_code145_index003
  · exact mixed_row_code145_index004
  · exact mixed_row_code145_index005
  · exact mixed_row_code145_index006
  · exact mixed_row_code145_index007
  · exact mixed_row_code145_index008
  · exact mixed_row_code145_index009
  · exact mixed_row_code145_index010
  · exact mixed_row_code145_index011
  · exact mixed_row_code145_index012
  · exact mixed_row_code145_index013
  · exact mixed_row_code145_index014
  · exact mixed_row_code145_index015
  · exact mixed_row_code145_index016
  · exact mixed_row_code145_index017
  · exact mixed_row_code145_index018
  · exact mixed_row_code145_index019
  · exact mixed_row_code145_index020
  · exact mixed_row_code145_index021
  · exact mixed_row_code145_index022
  · exact mixed_row_code145_index023
  · exact mixed_row_code145_index024
  · exact mixed_row_code145_index025
  · exact mixed_row_code145_index026
  · exact mixed_row_code145_index027

end PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data
