/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/RowsPart01
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/RowsPart01.holo_row_code049_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes048Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code049_index000 :
    HoloNaturalRow directData (49 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 49 0 56 (sortPair 0 56) 1
  · change directData.holoMaps[49]!.pairNumbers[0]! = 56
    rw [holo_numbers_code049]
    decide
  · exact row_decode_of_list_query directData 56 (sortPair 0 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 56) 0 0 1 3 49
      masks000 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[49]!.signs[0]! = 1
    rw [holo_signs_code049]
    decide
  · exact Or.inl rfl

theorem holo_row_code049_index001 :
    HoloNaturalRow directData (49 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 49 1 1592 (sortPair 30 47) 1
  · change directData.holoMaps[49]!.pairNumbers[1]! = 1592
    rw [holo_numbers_code049]
    decide
  · exact row_decode_of_list_query directData 1592 (sortPair 30 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 30 47) 0 2 1 1 49
      masks030 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[49]!.signs[1]! = 1
    rw [holo_signs_code049]
    decide
  · exact Or.inl rfl

theorem holo_row_code049_index002 :
    HoloNaturalRow directData (49 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 49 2 1629 (sortPair 31 48) 1
  · change directData.holoMaps[49]!.pairNumbers[2]! = 1629
    rw [holo_numbers_code049]
    decide
  · exact row_decode_of_list_query directData 1629 (sortPair 31 48) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 31 48) 8 2 9 1 49
      masks031 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[49]!.signs[2]! = 1
    rw [holo_signs_code049]
    decide
  · exact Or.inl rfl

theorem holo_row_code049_index003 :
    HoloNaturalRow directData (49 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 49 3 1665 (sortPair 32 49) 1
  · change directData.holoMaps[49]!.pairNumbers[3]! = 1665
    rw [holo_numbers_code049]
    decide
  · exact row_decode_of_list_query directData 1665 (sortPair 32 49) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 32 49) 8 10 9 9 49
      masks032 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[49]!.signs[3]! = 1
    rw [holo_signs_code049]
    decide
  · exact Or.inl rfl

theorem holo_row_code049_index004 :
    HoloNaturalRow directData (49 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 49 4 1700 (sortPair 33 50) 1
  · change directData.holoMaps[49]!.pairNumbers[4]! = 1700
    rw [holo_numbers_code049]
    decide
  · exact row_decode_of_list_query directData 1700 (sortPair 33 50) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 33 50) 0 10 1 9 49
      masks033 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[49]!.signs[4]! = 1
    rw [holo_signs_code049]
    decide
  · exact Or.inl rfl

theorem holo_row_code049_index005 :
    HoloNaturalRow directData (49 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 49 5 1734 (sortPair 34 51) 1
  · change directData.holoMaps[49]!.pairNumbers[5]! = 1734
    rw [holo_numbers_code049]
    decide
  · exact row_decode_of_list_query directData 1734 (sortPair 34 51) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 34 51) 4 2 5 1 49
      masks034 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[49]!.signs[5]! = 1
    rw [holo_signs_code049]
    decide
  · exact Or.inl rfl

theorem holo_row_code049_index006 :
    HoloNaturalRow directData (49 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 49 6 1767 (sortPair 35 52) 1
  · change directData.holoMaps[49]!.pairNumbers[6]! = 1767
    rw [holo_numbers_code049]
    decide
  · exact row_decode_of_list_query directData 1767 (sortPair 35 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 35 52) 4 6 5 5 49
      masks035 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[49]!.signs[6]! = 1
    rw [holo_signs_code049]
    decide
  · exact Or.inl rfl

theorem holo_row_code049_index007 :
    HoloNaturalRow directData (49 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 49 7 1799 (sortPair 36 53) 1
  · change directData.holoMaps[49]!.pairNumbers[7]! = 1799
    rw [holo_numbers_code049]
    decide
  · exact row_decode_of_list_query directData 1799 (sortPair 36 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 36 53) 0 6 1 5 49
      masks036 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[49]!.signs[7]! = 1
    rw [holo_signs_code049]
    decide
  · exact Or.inl rfl

theorem holo_row_code049_index008 :
    HoloNaturalRow directData (49 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 49 8 1319 (sortPair 23 54) (-1)
  · change directData.holoMaps[49]!.pairNumbers[8]! = 1319
    rw [holo_numbers_code049]
    decide
  · exact row_decode_of_list_query directData 1319 (sortPair 23 54) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 23 54) 2 2 3 1 49
      masks023 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[49]!.signs[8]! = (-1)
    rw [holo_signs_code049]
    decide
  · exact Or.inr rfl

theorem holo_row_code049_index009 :
    HoloNaturalRow directData (49 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 49 9 991 (sortPair 16 55) (-1)
  · change directData.holoMaps[49]!.pairNumbers[9]! = 991
    rw [holo_numbers_code049]
    decide
  · exact row_decode_of_list_query directData 991 (sortPair 16 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 16 55) 2 0 3 3 49
      masks016 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[49]!.signs[9]! = (-1)
    rw [holo_signs_code049]
    decide
  · exact Or.inr rfl

theorem holo_row_code049_index010 :
    HoloNaturalRow directData (49 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 49 10 1842 (sortPair 37 66) (-1)
  · change directData.holoMaps[49]!.pairNumbers[10]! = 1842
    rw [holo_numbers_code049]
    decide
  · exact row_decode_of_list_query directData 1842 (sortPair 37 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 37 66) 1 0 0 3 49
      masks037 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[49]!.signs[10]! = (-1)
    rw [holo_signs_code049]
    decide
  · exact Or.inr rfl

theorem holo_row_code049_index011 :
    HoloNaturalRow directData (49 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 49 11 2058 (sortPair 46 57) (-1)
  · change directData.holoMaps[49]!.pairNumbers[11]! = 2058
    rw [holo_numbers_code049]
    decide
  · exact row_decode_of_list_query directData 2058 (sortPair 46 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 46 57) 1 2 0 1 49
      masks046 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[49]!.signs[11]! = (-1)
    rw [holo_signs_code049]
    decide
  · exact Or.inr rfl

theorem holo_row_code049_index012 :
    HoloNaturalRow directData (49 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 49 12 2044 (sortPair 45 64) 1
  · change directData.holoMaps[49]!.pairNumbers[12]! = 2044
    rw [holo_numbers_code049]
    decide
  · exact row_decode_of_list_query directData 2044 (sortPair 45 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 45 64) 3 2 2 1 49
      masks045 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[49]!.signs[12]! = 1
    rw [holo_signs_code049]
    decide
  · exact Or.inl rfl

theorem holo_row_code049_index013 :
    HoloNaturalRow directData (49 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 49 13 2023 (sortPair 44 65) 1
  · change directData.holoMaps[49]!.pairNumbers[13]! = 2023
    rw [holo_numbers_code049]
    decide
  · exact row_decode_of_list_query directData 2023 (sortPair 44 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 44 65) 3 0 2 3 49
      masks044 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[49]!.signs[13]! = 1
    rw [holo_signs_code049]
    decide
  · exact Or.inl rfl

theorem holo_rows_code049 :
    ∀ i : Fin ((holoCoordinates directData).gram 49).dimension,
      HoloRowSound directData (49 : Fin 256) i := by
  apply holo_rows_of_natural directData 49 14 holo_dimension_code049
  intro j
  fin_cases j
  · exact holo_row_code049_index000
  · exact holo_row_code049_index001
  · exact holo_row_code049_index002
  · exact holo_row_code049_index003
  · exact holo_row_code049_index004
  · exact holo_row_code049_index005
  · exact holo_row_code049_index006
  · exact holo_row_code049_index007
  · exact holo_row_code049_index008
  · exact holo_row_code049_index009
  · exact holo_row_code049_index010
  · exact holo_row_code049_index011
  · exact holo_row_code049_index012
  · exact holo_row_code049_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code049_index000 :
    MixedNaturalRow directData (49 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 49 0 56 (0,56) 1
  · change directData.mixedMaps[49]!.pairNumbers[0]! = 56
    rw [mixed_numbers_code049]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (0,56) 0 0 1 3 49
      masks000 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[49]!.signs[0]! = 1
    rw [mixed_signs_code049]
    decide
  · exact Or.inl rfl

theorem mixed_row_code049_index001 :
    MixedNaturalRow directData (49 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 49 1 2057 (30,47) 1
  · change directData.mixedMaps[49]!.pairNumbers[1]! = 2057
    rw [mixed_numbers_code049]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (30,47) 0 2 1 1 49
      masks030 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[49]!.signs[1]! = 1
    rw [mixed_signs_code049]
    decide
  · exact Or.inl rfl

theorem mixed_row_code049_index002 :
    MixedNaturalRow directData (49 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 49 2 2125 (31,48) 1
  · change directData.mixedMaps[49]!.pairNumbers[2]! = 2125
    rw [mixed_numbers_code049]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (31,48) 8 2 9 1 49
      masks031 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[49]!.signs[2]! = 1
    rw [mixed_signs_code049]
    decide
  · exact Or.inl rfl

theorem mixed_row_code049_index003 :
    MixedNaturalRow directData (49 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 49 3 2193 (32,49) 1
  · change directData.mixedMaps[49]!.pairNumbers[3]! = 2193
    rw [mixed_numbers_code049]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (32,49) 8 10 9 9 49
      masks032 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[49]!.signs[3]! = 1
    rw [mixed_signs_code049]
    decide
  · exact Or.inl rfl

theorem mixed_row_code049_index004 :
    MixedNaturalRow directData (49 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 49 4 2261 (33,50) 1
  · change directData.mixedMaps[49]!.pairNumbers[4]! = 2261
    rw [mixed_numbers_code049]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (33,50) 0 10 1 9 49
      masks033 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[49]!.signs[4]! = 1
    rw [mixed_signs_code049]
    decide
  · exact Or.inl rfl

theorem mixed_row_code049_index005 :
    MixedNaturalRow directData (49 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 49 5 2329 (34,51) 1
  · change directData.mixedMaps[49]!.pairNumbers[5]! = 2329
    rw [mixed_numbers_code049]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (34,51) 4 2 5 1 49
      masks034 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[49]!.signs[5]! = 1
    rw [mixed_signs_code049]
    decide
  · exact Or.inl rfl

theorem mixed_row_code049_index006 :
    MixedNaturalRow directData (49 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 49 6 2397 (35,52) 1
  · change directData.mixedMaps[49]!.pairNumbers[6]! = 2397
    rw [mixed_numbers_code049]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (35,52) 4 6 5 5 49
      masks035 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[49]!.signs[6]! = 1
    rw [mixed_signs_code049]
    decide
  · exact Or.inl rfl

theorem mixed_row_code049_index007 :
    MixedNaturalRow directData (49 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 49 7 2465 (36,53) 1
  · change directData.mixedMaps[49]!.pairNumbers[7]! = 2465
    rw [mixed_numbers_code049]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (36,53) 0 6 1 5 49
      masks036 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[49]!.signs[7]! = 1
    rw [mixed_signs_code049]
    decide
  · exact Or.inl rfl

theorem mixed_row_code049_index008 :
    MixedNaturalRow directData (49 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 49 8 1595 (23,54) (-1)
  · change directData.mixedMaps[49]!.pairNumbers[8]! = 1595
    rw [mixed_numbers_code049]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (23,54) 2 2 3 1 49
      masks023 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[49]!.signs[8]! = (-1)
    rw [mixed_signs_code049]
    decide
  · exact Or.inr rfl

theorem mixed_row_code049_index009 :
    MixedNaturalRow directData (49 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 49 9 1127 (16,55) (-1)
  · change directData.mixedMaps[49]!.pairNumbers[9]! = 1127
    rw [mixed_numbers_code049]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (16,55) 2 0 3 3 49
      masks016 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[49]!.signs[9]! = (-1)
    rw [mixed_signs_code049]
    decide
  · exact Or.inr rfl

theorem mixed_row_code049_index010 :
    MixedNaturalRow directData (49 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 49 10 3179 (47,30) 1
  · change directData.mixedMaps[49]!.pairNumbers[10]! = 3179
    rw [mixed_numbers_code049]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (47,30) 1 1 0 2 49
      masks047 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[49]!.signs[10]! = 1
    rw [mixed_signs_code049]
    decide
  · exact Or.inl rfl

theorem mixed_row_code049_index011 :
    MixedNaturalRow directData (49 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 49 11 3247 (48,31) 1
  · change directData.mixedMaps[49]!.pairNumbers[11]! = 3247
    rw [mixed_numbers_code049]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (48,31) 9 1 8 2 49
      masks048 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[49]!.signs[11]! = 1
    rw [mixed_signs_code049]
    decide
  · exact Or.inl rfl

theorem mixed_row_code049_index012 :
    MixedNaturalRow directData (49 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 49 12 3315 (49,32) 1
  · change directData.mixedMaps[49]!.pairNumbers[12]! = 3315
    rw [mixed_numbers_code049]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (49,32) 9 9 8 10 49
      masks049 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[49]!.signs[12]! = 1
    rw [mixed_signs_code049]
    decide
  · exact Or.inl rfl

theorem mixed_row_code049_index013 :
    MixedNaturalRow directData (49 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 49 13 3383 (50,33) 1
  · change directData.mixedMaps[49]!.pairNumbers[13]! = 3383
    rw [mixed_numbers_code049]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (50,33) 1 9 0 10 49
      masks050 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[49]!.signs[13]! = 1
    rw [mixed_signs_code049]
    decide
  · exact Or.inl rfl

theorem mixed_row_code049_index014 :
    MixedNaturalRow directData (49 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 49 14 3451 (51,34) 1
  · change directData.mixedMaps[49]!.pairNumbers[14]! = 3451
    rw [mixed_numbers_code049]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (51,34) 5 1 4 2 49
      masks051 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[49]!.signs[14]! = 1
    rw [mixed_signs_code049]
    decide
  · exact Or.inl rfl

theorem mixed_row_code049_index015 :
    MixedNaturalRow directData (49 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 49 15 3519 (52,35) 1
  · change directData.mixedMaps[49]!.pairNumbers[15]! = 3519
    rw [mixed_numbers_code049]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (52,35) 5 5 4 6 49
      masks052 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[49]!.signs[15]! = 1
    rw [mixed_signs_code049]
    decide
  · exact Or.inl rfl

theorem mixed_row_code049_index016 :
    MixedNaturalRow directData (49 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 49 16 3587 (53,36) 1
  · change directData.mixedMaps[49]!.pairNumbers[16]! = 3587
    rw [mixed_numbers_code049]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (53,36) 1 5 0 6 49
      masks053 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[49]!.signs[16]! = 1
    rw [mixed_signs_code049]
    decide
  · exact Or.inl rfl

theorem mixed_row_code049_index017 :
    MixedNaturalRow directData (49 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 49 17 3752 (56,0) 1
  · change directData.mixedMaps[49]!.pairNumbers[17]! = 3752
    rw [mixed_numbers_code049]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (56,0) 1 3 0 0 49
      masks056 masks000 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[49]!.signs[17]! = 1
    rw [mixed_signs_code049]
    decide
  · exact Or.inl rfl

theorem mixed_row_code049_index018 :
    MixedNaturalRow directData (49 : Fin 256) 18 := by
  apply mixed_natural_row_of_queries directData 49 18 3701 (55,16) (-1)
  · change directData.mixedMaps[49]!.pairNumbers[18]! = 3701
    rw [mixed_numbers_code049]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (55,16) 3 3 2 0 49
      masks055 masks016 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[49]!.signs[18]! = (-1)
    rw [mixed_signs_code049]
    decide
  · exact Or.inr rfl

theorem mixed_row_code049_index019 :
    MixedNaturalRow directData (49 : Fin 256) 19 := by
  apply mixed_natural_row_of_queries directData 49 19 3641 (54,23) (-1)
  · change directData.mixedMaps[49]!.pairNumbers[19]! = 3641
    rw [mixed_numbers_code049]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (54,23) 3 1 2 2 49
      masks054 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[49]!.signs[19]! = (-1)
    rw [mixed_signs_code049]
    decide
  · exact Or.inr rfl

theorem mixed_row_code049_index020 :
    MixedNaturalRow directData (49 : Fin 256) 20 := by
  apply mixed_natural_row_of_queries directData 49 20 2545 (37,66) (-1)
  · change directData.mixedMaps[49]!.pairNumbers[20]! = 2545
    rw [mixed_numbers_code049]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (37,66) 1 0 0 3 49
      masks037 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[49]!.signs[20]! = (-1)
    rw [mixed_signs_code049]
    decide
  · exact Or.inr rfl

theorem mixed_row_code049_index021 :
    MixedNaturalRow directData (49 : Fin 256) 21 := by
  apply mixed_natural_row_of_queries directData 49 21 3139 (46,57) (-1)
  · change directData.mixedMaps[49]!.pairNumbers[21]! = 3139
    rw [mixed_numbers_code049]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (46,57) 1 2 0 1 49
      masks046 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[49]!.signs[21]! = (-1)
    rw [mixed_signs_code049]
    decide
  · exact Or.inr rfl

theorem mixed_row_code049_index022 :
    MixedNaturalRow directData (49 : Fin 256) 22 := by
  apply mixed_natural_row_of_queries directData 49 22 3079 (45,64) 1
  · change directData.mixedMaps[49]!.pairNumbers[22]! = 3079
    rw [mixed_numbers_code049]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (45,64) 3 2 2 1 49
      masks045 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[49]!.signs[22]! = 1
    rw [mixed_signs_code049]
    decide
  · exact Or.inl rfl

theorem mixed_row_code049_index023 :
    MixedNaturalRow directData (49 : Fin 256) 23 := by
  apply mixed_natural_row_of_queries directData 49 23 3013 (44,65) 1
  · change directData.mixedMaps[49]!.pairNumbers[23]! = 3013
    rw [mixed_numbers_code049]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (44,65) 3 0 2 3 49
      masks044 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[49]!.signs[23]! = 1
    rw [mixed_signs_code049]
    decide
  · exact Or.inl rfl

theorem mixed_row_code049_index024 :
    MixedNaturalRow directData (49 : Fin 256) 24 := by
  apply mixed_natural_row_of_queries directData 49 24 3865 (57,46) (-1)
  · change directData.mixedMaps[49]!.pairNumbers[24]! = 3865
    rw [mixed_numbers_code049]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (57,46) 0 1 1 2 49
      masks057 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[49]!.signs[24]! = (-1)
    rw [mixed_signs_code049]
    decide
  · exact Or.inr rfl

theorem mixed_row_code049_index025 :
    MixedNaturalRow directData (49 : Fin 256) 25 := by
  apply mixed_natural_row_of_queries directData 49 25 4459 (66,37) (-1)
  · change directData.mixedMaps[49]!.pairNumbers[25]! = 4459
    rw [mixed_numbers_code049]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (66,37) 0 3 1 0 49
      masks066 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[49]!.signs[25]! = (-1)
    rw [mixed_signs_code049]
    decide
  · exact Or.inr rfl

theorem mixed_row_code049_index026 :
    MixedNaturalRow directData (49 : Fin 256) 26 := by
  apply mixed_natural_row_of_queries directData 49 26 4399 (65,44) 1
  · change directData.mixedMaps[49]!.pairNumbers[26]! = 4399
    rw [mixed_numbers_code049]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (65,44) 2 3 3 0 49
      masks065 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[49]!.signs[26]! = 1
    rw [mixed_signs_code049]
    decide
  · exact Or.inl rfl

theorem mixed_row_code049_index027 :
    MixedNaturalRow directData (49 : Fin 256) 27 := by
  apply mixed_natural_row_of_queries directData 49 27 4333 (64,45) 1
  · change directData.mixedMaps[49]!.pairNumbers[27]! = 4333
    rw [mixed_numbers_code049]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (64,45) 2 1 3 2 49
      masks064 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[49]!.signs[27]! = 1
    rw [mixed_signs_code049]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code049 :
    ∀ i : Fin ((mixedCoordinates directData).gram 49).dimension,
      MixedRowSound directData (49 : Fin 256) i := by
  apply mixed_rows_of_natural directData 49 28 mixed_dimension_code049
  intro j
  fin_cases j
  · exact mixed_row_code049_index000
  · exact mixed_row_code049_index001
  · exact mixed_row_code049_index002
  · exact mixed_row_code049_index003
  · exact mixed_row_code049_index004
  · exact mixed_row_code049_index005
  · exact mixed_row_code049_index006
  · exact mixed_row_code049_index007
  · exact mixed_row_code049_index008
  · exact mixed_row_code049_index009
  · exact mixed_row_code049_index010
  · exact mixed_row_code049_index011
  · exact mixed_row_code049_index012
  · exact mixed_row_code049_index013
  · exact mixed_row_code049_index014
  · exact mixed_row_code049_index015
  · exact mixed_row_code049_index016
  · exact mixed_row_code049_index017
  · exact mixed_row_code049_index018
  · exact mixed_row_code049_index019
  · exact mixed_row_code049_index020
  · exact mixed_row_code049_index021
  · exact mixed_row_code049_index022
  · exact mixed_row_code049_index023
  · exact mixed_row_code049_index024
  · exact mixed_row_code049_index025
  · exact mixed_row_code049_index026
  · exact mixed_row_code049_index027

end PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data
