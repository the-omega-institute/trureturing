/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/RowsPart05
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/RowsPart05.holo_row_code085_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes080Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code085_index000 :
    HoloNaturalRow directData (85 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 85 0 52 (sortPair 0 52) 1
  · change directData.holoMaps[85]!.pairNumbers[0]! = 52
    rw [holo_numbers_code085]
    decide
  · exact row_decode_of_list_query directData 52 (sortPair 0 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 52) 0 0 5 5 85
      masks000 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[85]!.signs[0]! = 1
    rw [holo_signs_code085]
    decide
  · exact Or.inl rfl

theorem holo_row_code085_index001 :
    HoloNaturalRow directData (85 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 85 1 547 (sortPair 8 47) 1
  · change directData.holoMaps[85]!.pairNumbers[1]! = 547
    rw [holo_numbers_code085]
    decide
  · exact row_decode_of_list_query directData 547 (sortPair 8 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 8 47) 4 4 1 1 85
      masks008 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[85]!.signs[1]! = 1
    rw [holo_signs_code085]
    decide
  · exact Or.inl rfl

theorem holo_row_code085_index002 :
    HoloNaturalRow directData (85 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 85 2 606 (sortPair 9 48) 1
  · change directData.holoMaps[85]!.pairNumbers[2]! = 606
    rw [holo_numbers_code085]
    decide
  · exact row_decode_of_list_query directData 606 (sortPair 9 48) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 9 48) 12 4 9 1 85
      masks009 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[85]!.signs[2]! = 1
    rw [holo_signs_code085]
    decide
  · exact Or.inl rfl

theorem holo_row_code085_index003 :
    HoloNaturalRow directData (85 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 85 3 664 (sortPair 10 49) 1
  · change directData.holoMaps[85]!.pairNumbers[3]! = 664
    rw [holo_numbers_code085]
    decide
  · exact row_decode_of_list_query directData 664 (sortPair 10 49) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 49) 12 12 9 9 85
      masks010 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[85]!.signs[3]! = 1
    rw [holo_signs_code085]
    decide
  · exact Or.inl rfl

theorem holo_row_code085_index004 :
    HoloNaturalRow directData (85 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 85 4 721 (sortPair 11 50) 1
  · change directData.holoMaps[85]!.pairNumbers[4]! = 721
    rw [holo_numbers_code085]
    decide
  · exact row_decode_of_list_query directData 721 (sortPair 11 50) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 50) 4 12 1 9 85
      masks011 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[85]!.signs[4]! = 1
    rw [holo_signs_code085]
    decide
  · exact Or.inl rfl

theorem holo_row_code085_index005 :
    HoloNaturalRow directData (85 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 85 5 1230 (sortPair 21 54) 1
  · change directData.holoMaps[85]!.pairNumbers[5]! = 1230
    rw [holo_numbers_code085]
    decide
  · exact row_decode_of_list_query directData 1230 (sortPair 21 54) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 21 54) 6 4 3 1 85
      masks021 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[85]!.signs[5]! = 1
    rw [holo_signs_code085]
    decide
  · exact Or.inl rfl

theorem holo_row_code085_index006 :
    HoloNaturalRow directData (85 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 85 6 1525 (sortPair 28 55) 1
  · change directData.holoMaps[85]!.pairNumbers[6]! = 1525
    rw [holo_numbers_code085]
    decide
  · exact row_decode_of_list_query directData 1525 (sortPair 28 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 28 55) 6 6 3 3 85
      masks028 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[85]!.signs[6]! = 1
    rw [holo_signs_code085]
    decide
  · exact Or.inl rfl

theorem holo_row_code085_index007 :
    HoloNaturalRow directData (85 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 85 7 1771 (sortPair 35 56) 1
  · change directData.holoMaps[85]!.pairNumbers[7]! = 1771
    rw [holo_numbers_code085]
    decide
  · exact row_decode_of_list_query directData 1771 (sortPair 35 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 35 56) 4 6 1 3 85
      masks035 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[85]!.signs[7]! = 1
    rw [holo_signs_code085]
    decide
  · exact Or.inl rfl

theorem holo_row_code085_index008 :
    HoloNaturalRow directData (85 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 85 8 311 (sortPair 4 53) (-1)
  · change directData.holoMaps[85]!.pairNumbers[8]! = 311
    rw [holo_numbers_code085]
    decide
  · exact row_decode_of_list_query directData 311 (sortPair 4 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 53) 4 0 1 5 85
      masks004 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[85]!.signs[8]! = (-1)
    rw [holo_signs_code085]
    decide
  · exact Or.inr rfl

theorem holo_row_code085_index009 :
    HoloNaturalRow directData (85 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 85 9 777 (sortPair 12 51) (-1)
  · change directData.holoMaps[85]!.pairNumbers[9]! = 777
    rw [holo_numbers_code085]
    decide
  · exact row_decode_of_list_query directData 777 (sortPair 12 51) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 12 51) 0 4 5 1 85
      masks012 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[85]!.signs[9]! = (-1)
    rw [holo_signs_code085]
    decide
  · exact Or.inr rfl

theorem holo_row_code085_index010 :
    HoloNaturalRow directData (85 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 85 10 1838 (sortPair 37 62) (-1)
  · change directData.holoMaps[85]!.pairNumbers[10]! = 1838
    rw [holo_numbers_code085]
    decide
  · exact row_decode_of_list_query directData 1838 (sortPair 37 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 37 62) 1 0 4 5 85
      masks037 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[85]!.signs[10]! = (-1)
    rw [holo_signs_code085]
    decide
  · exact Or.inr rfl

theorem holo_row_code085_index011 :
    HoloNaturalRow directData (85 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 85 11 1968 (sortPair 42 57) (-1)
  · change directData.holoMaps[85]!.pairNumbers[11]! = 1968
    rw [holo_numbers_code085]
    decide
  · exact row_decode_of_list_query directData 1968 (sortPair 42 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 42 57) 5 4 0 1 85
      masks042 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[85]!.signs[11]! = (-1)
    rw [holo_signs_code085]
    decide
  · exact Or.inr rfl

theorem holo_row_code085_index012 :
    HoloNaturalRow directData (85 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 85 12 1949 (sortPair 41 63) 1
  · change directData.holoMaps[85]!.pairNumbers[12]! = 1949
    rw [holo_numbers_code085]
    decide
  · exact row_decode_of_list_query directData 1949 (sortPair 41 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 41 63) 5 0 0 5 85
      masks041 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[85]!.signs[12]! = 1
    rw [holo_signs_code085]
    decide
  · exact Or.inl rfl

theorem holo_row_code085_index013 :
    HoloNaturalRow directData (85 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 85 13 1996 (sortPair 43 61) 1
  · change directData.holoMaps[85]!.pairNumbers[13]! = 1996
    rw [holo_numbers_code085]
    decide
  · exact row_decode_of_list_query directData 1996 (sortPair 43 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 43 61) 1 4 4 1 85
      masks043 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[85]!.signs[13]! = 1
    rw [holo_signs_code085]
    decide
  · exact Or.inl rfl

theorem holo_rows_code085 :
    ∀ i : Fin ((holoCoordinates directData).gram 85).dimension,
      HoloRowSound directData (85 : Fin 256) i := by
  apply holo_rows_of_natural directData 85 14 holo_dimension_code085
  intro j
  fin_cases j
  · exact holo_row_code085_index000
  · exact holo_row_code085_index001
  · exact holo_row_code085_index002
  · exact holo_row_code085_index003
  · exact holo_row_code085_index004
  · exact holo_row_code085_index005
  · exact holo_row_code085_index006
  · exact holo_row_code085_index007
  · exact holo_row_code085_index008
  · exact holo_row_code085_index009
  · exact holo_row_code085_index010
  · exact holo_row_code085_index011
  · exact holo_row_code085_index012
  · exact holo_row_code085_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code085_index000 :
    MixedNaturalRow directData (85 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 85 0 52 (0,52) 1
  · change directData.mixedMaps[85]!.pairNumbers[0]! = 52
    rw [mixed_numbers_code085]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (0,52) 0 0 5 5 85
      masks000 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[85]!.signs[0]! = 1
    rw [mixed_signs_code085]
    decide
  · exact Or.inl rfl

theorem mixed_row_code085_index001 :
    MixedNaturalRow directData (85 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 85 1 583 (8,47) 1
  · change directData.mixedMaps[85]!.pairNumbers[1]! = 583
    rw [mixed_numbers_code085]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (8,47) 4 4 1 1 85
      masks008 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[85]!.signs[1]! = 1
    rw [mixed_signs_code085]
    decide
  · exact Or.inl rfl

theorem mixed_row_code085_index002 :
    MixedNaturalRow directData (85 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 85 2 651 (9,48) 1
  · change directData.mixedMaps[85]!.pairNumbers[2]! = 651
    rw [mixed_numbers_code085]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (9,48) 12 4 9 1 85
      masks009 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[85]!.signs[2]! = 1
    rw [mixed_signs_code085]
    decide
  · exact Or.inl rfl

theorem mixed_row_code085_index003 :
    MixedNaturalRow directData (85 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 85 3 719 (10,49) 1
  · change directData.mixedMaps[85]!.pairNumbers[3]! = 719
    rw [mixed_numbers_code085]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (10,49) 12 12 9 9 85
      masks010 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[85]!.signs[3]! = 1
    rw [mixed_signs_code085]
    decide
  · exact Or.inl rfl

theorem mixed_row_code085_index004 :
    MixedNaturalRow directData (85 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 85 4 787 (11,50) 1
  · change directData.mixedMaps[85]!.pairNumbers[4]! = 787
    rw [mixed_numbers_code085]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (11,50) 4 12 1 9 85
      masks011 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[85]!.signs[4]! = 1
    rw [mixed_signs_code085]
    decide
  · exact Or.inl rfl

theorem mixed_row_code085_index005 :
    MixedNaturalRow directData (85 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 85 5 1461 (21,54) 1
  · change directData.mixedMaps[85]!.pairNumbers[5]! = 1461
    rw [mixed_numbers_code085]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (21,54) 6 4 3 1 85
      masks021 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[85]!.signs[5]! = 1
    rw [mixed_signs_code085]
    decide
  · exact Or.inl rfl

theorem mixed_row_code085_index006 :
    MixedNaturalRow directData (85 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 85 6 1931 (28,55) 1
  · change directData.mixedMaps[85]!.pairNumbers[6]! = 1931
    rw [mixed_numbers_code085]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (28,55) 6 6 3 3 85
      masks028 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[85]!.signs[6]! = 1
    rw [mixed_signs_code085]
    decide
  · exact Or.inl rfl

theorem mixed_row_code085_index007 :
    MixedNaturalRow directData (85 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 85 7 2401 (35,56) 1
  · change directData.mixedMaps[85]!.pairNumbers[7]! = 2401
    rw [mixed_numbers_code085]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (35,56) 4 6 1 3 85
      masks035 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[85]!.signs[7]! = 1
    rw [mixed_signs_code085]
    decide
  · exact Or.inl rfl

theorem mixed_row_code085_index008 :
    MixedNaturalRow directData (85 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 85 8 321 (4,53) (-1)
  · change directData.mixedMaps[85]!.pairNumbers[8]! = 321
    rw [mixed_numbers_code085]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (4,53) 4 0 1 5 85
      masks004 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[85]!.signs[8]! = (-1)
    rw [mixed_signs_code085]
    decide
  · exact Or.inr rfl

theorem mixed_row_code085_index009 :
    MixedNaturalRow directData (85 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 85 9 855 (12,51) (-1)
  · change directData.mixedMaps[85]!.pairNumbers[9]! = 855
    rw [mixed_numbers_code085]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (12,51) 0 4 5 1 85
      masks012 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[85]!.signs[9]! = (-1)
    rw [mixed_signs_code085]
    decide
  · exact Or.inr rfl

theorem mixed_row_code085_index010 :
    MixedNaturalRow directData (85 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 85 10 3157 (47,8) 1
  · change directData.mixedMaps[85]!.pairNumbers[10]! = 3157
    rw [mixed_numbers_code085]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (47,8) 1 1 4 4 85
      masks047 masks008 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[85]!.signs[10]! = 1
    rw [mixed_signs_code085]
    decide
  · exact Or.inl rfl

theorem mixed_row_code085_index011 :
    MixedNaturalRow directData (85 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 85 11 3225 (48,9) 1
  · change directData.mixedMaps[85]!.pairNumbers[11]! = 3225
    rw [mixed_numbers_code085]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (48,9) 9 1 12 4 85
      masks048 masks009 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[85]!.signs[11]! = 1
    rw [mixed_signs_code085]
    decide
  · exact Or.inl rfl

theorem mixed_row_code085_index012 :
    MixedNaturalRow directData (85 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 85 12 3293 (49,10) 1
  · change directData.mixedMaps[85]!.pairNumbers[12]! = 3293
    rw [mixed_numbers_code085]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (49,10) 9 9 12 12 85
      masks049 masks010 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[85]!.signs[12]! = 1
    rw [mixed_signs_code085]
    decide
  · exact Or.inl rfl

theorem mixed_row_code085_index013 :
    MixedNaturalRow directData (85 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 85 13 3361 (50,11) 1
  · change directData.mixedMaps[85]!.pairNumbers[13]! = 3361
    rw [mixed_numbers_code085]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (50,11) 1 9 4 12 85
      masks050 masks011 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[85]!.signs[13]! = 1
    rw [mixed_signs_code085]
    decide
  · exact Or.inl rfl

theorem mixed_row_code085_index014 :
    MixedNaturalRow directData (85 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 85 14 3639 (54,21) 1
  · change directData.mixedMaps[85]!.pairNumbers[14]! = 3639
    rw [mixed_numbers_code085]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (54,21) 3 1 6 4 85
      masks054 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[85]!.signs[14]! = 1
    rw [mixed_signs_code085]
    decide
  · exact Or.inl rfl

theorem mixed_row_code085_index015 :
    MixedNaturalRow directData (85 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 85 15 3713 (55,28) 1
  · change directData.mixedMaps[85]!.pairNumbers[15]! = 3713
    rw [mixed_numbers_code085]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (55,28) 3 3 6 6 85
      masks055 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[85]!.signs[15]! = 1
    rw [mixed_signs_code085]
    decide
  · exact Or.inl rfl

theorem mixed_row_code085_index016 :
    MixedNaturalRow directData (85 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 85 16 3787 (56,35) 1
  · change directData.mixedMaps[85]!.pairNumbers[16]! = 3787
    rw [mixed_numbers_code085]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (56,35) 1 3 4 6 85
      masks056 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[85]!.signs[16]! = 1
    rw [mixed_signs_code085]
    decide
  · exact Or.inl rfl

theorem mixed_row_code085_index017 :
    MixedNaturalRow directData (85 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 85 17 3484 (52,0) 1
  · change directData.mixedMaps[85]!.pairNumbers[17]! = 3484
    rw [mixed_numbers_code085]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (52,0) 5 5 0 0 85
      masks052 masks000 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[85]!.signs[17]! = 1
    rw [mixed_signs_code085]
    decide
  · exact Or.inl rfl

theorem mixed_row_code085_index018 :
    MixedNaturalRow directData (85 : Fin 256) 18 := by
  apply mixed_natural_row_of_queries directData 85 18 3429 (51,12) (-1)
  · change directData.mixedMaps[85]!.pairNumbers[18]! = 3429
    rw [mixed_numbers_code085]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (51,12) 5 1 0 4 85
      masks051 masks012 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[85]!.signs[18]! = (-1)
    rw [mixed_signs_code085]
    decide
  · exact Or.inr rfl

theorem mixed_row_code085_index019 :
    MixedNaturalRow directData (85 : Fin 256) 19 := by
  apply mixed_natural_row_of_queries directData 85 19 3555 (53,4) (-1)
  · change directData.mixedMaps[85]!.pairNumbers[19]! = 3555
    rw [mixed_numbers_code085]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (53,4) 1 5 4 0 85
      masks053 masks004 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[85]!.signs[19]! = (-1)
    rw [mixed_signs_code085]
    decide
  · exact Or.inr rfl

theorem mixed_row_code085_index020 :
    MixedNaturalRow directData (85 : Fin 256) 20 := by
  apply mixed_natural_row_of_queries directData 85 20 2541 (37,62) (-1)
  · change directData.mixedMaps[85]!.pairNumbers[20]! = 2541
    rw [mixed_numbers_code085]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (37,62) 1 0 4 5 85
      masks037 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[85]!.signs[20]! = (-1)
    rw [mixed_signs_code085]
    decide
  · exact Or.inr rfl

theorem mixed_row_code085_index021 :
    MixedNaturalRow directData (85 : Fin 256) 21 := by
  apply mixed_natural_row_of_queries directData 85 21 2871 (42,57) (-1)
  · change directData.mixedMaps[85]!.pairNumbers[21]! = 2871
    rw [mixed_numbers_code085]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (42,57) 5 4 0 1 85
      masks042 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[85]!.signs[21]! = (-1)
    rw [mixed_signs_code085]
    decide
  · exact Or.inr rfl

theorem mixed_row_code085_index022 :
    MixedNaturalRow directData (85 : Fin 256) 22 := by
  apply mixed_natural_row_of_queries directData 85 22 2810 (41,63) 1
  · change directData.mixedMaps[85]!.pairNumbers[22]! = 2810
    rw [mixed_numbers_code085]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (41,63) 5 0 0 5 85
      masks041 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[85]!.signs[22]! = 1
    rw [mixed_signs_code085]
    decide
  · exact Or.inl rfl

theorem mixed_row_code085_index023 :
    MixedNaturalRow directData (85 : Fin 256) 23 := by
  apply mixed_natural_row_of_queries directData 85 23 2942 (43,61) 1
  · change directData.mixedMaps[85]!.pairNumbers[23]! = 2942
    rw [mixed_numbers_code085]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (43,61) 1 4 4 1 85
      masks043 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[85]!.signs[23]! = 1
    rw [mixed_signs_code085]
    decide
  · exact Or.inl rfl

theorem mixed_row_code085_index024 :
    MixedNaturalRow directData (85 : Fin 256) 24 := by
  apply mixed_natural_row_of_queries directData 85 24 3861 (57,42) (-1)
  · change directData.mixedMaps[85]!.pairNumbers[24]! = 3861
    rw [mixed_numbers_code085]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (57,42) 0 1 5 4 85
      masks057 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[85]!.signs[24]! = (-1)
    rw [mixed_signs_code085]
    decide
  · exact Or.inr rfl

theorem mixed_row_code085_index025 :
    MixedNaturalRow directData (85 : Fin 256) 25 := by
  apply mixed_natural_row_of_queries directData 85 25 4191 (62,37) (-1)
  · change directData.mixedMaps[85]!.pairNumbers[25]! = 4191
    rw [mixed_numbers_code085]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (62,37) 4 5 1 0 85
      masks062 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[85]!.signs[25]! = (-1)
    rw [mixed_signs_code085]
    decide
  · exact Or.inr rfl

theorem mixed_row_code085_index026 :
    MixedNaturalRow directData (85 : Fin 256) 26 := by
  apply mixed_natural_row_of_queries directData 85 26 4130 (61,43) 1
  · change directData.mixedMaps[85]!.pairNumbers[26]! = 4130
    rw [mixed_numbers_code085]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (61,43) 4 1 1 4 85
      masks061 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[85]!.signs[26]! = 1
    rw [mixed_signs_code085]
    decide
  · exact Or.inl rfl

theorem mixed_row_code085_index027 :
    MixedNaturalRow directData (85 : Fin 256) 27 := by
  apply mixed_natural_row_of_queries directData 85 27 4262 (63,41) 1
  · change directData.mixedMaps[85]!.pairNumbers[27]! = 4262
    rw [mixed_numbers_code085]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (63,41) 0 5 5 0 85
      masks063 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[85]!.signs[27]! = 1
    rw [mixed_signs_code085]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code085 :
    ∀ i : Fin ((mixedCoordinates directData).gram 85).dimension,
      MixedRowSound directData (85 : Fin 256) i := by
  apply mixed_rows_of_natural directData 85 28 mixed_dimension_code085
  intro j
  fin_cases j
  · exact mixed_row_code085_index000
  · exact mixed_row_code085_index001
  · exact mixed_row_code085_index002
  · exact mixed_row_code085_index003
  · exact mixed_row_code085_index004
  · exact mixed_row_code085_index005
  · exact mixed_row_code085_index006
  · exact mixed_row_code085_index007
  · exact mixed_row_code085_index008
  · exact mixed_row_code085_index009
  · exact mixed_row_code085_index010
  · exact mixed_row_code085_index011
  · exact mixed_row_code085_index012
  · exact mixed_row_code085_index013
  · exact mixed_row_code085_index014
  · exact mixed_row_code085_index015
  · exact mixed_row_code085_index016
  · exact mixed_row_code085_index017
  · exact mixed_row_code085_index018
  · exact mixed_row_code085_index019
  · exact mixed_row_code085_index020
  · exact mixed_row_code085_index021
  · exact mixed_row_code085_index022
  · exact mixed_row_code085_index023
  · exact mixed_row_code085_index024
  · exact mixed_row_code085_index025
  · exact mixed_row_code085_index026
  · exact mixed_row_code085_index027

end PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data
