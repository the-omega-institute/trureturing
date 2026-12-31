/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/RowsPart00
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/RowsPart00.holo_row_code048_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes048Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code048_index000 :
    HoloNaturalRow directData (48 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 48 0 66 (sortPair 0 66) 1
  · change directData.holoMaps[48]!.pairNumbers[0]! = 66
    rw [holo_numbers_code048]
    decide
  · exact row_decode_of_list_query directData 66 (sortPair 0 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 66) 0 0 0 3 48
      masks000 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[48]!.signs[0]! = 1
    rw [holo_signs_code048]
    decide
  · exact Or.inl rfl

theorem holo_row_code048_index001 :
    HoloNaturalRow directData (48 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 48 1 1602 (sortPair 30 57) 1
  · change directData.holoMaps[48]!.pairNumbers[1]! = 1602
    rw [holo_numbers_code048]
    decide
  · exact row_decode_of_list_query directData 1602 (sortPair 30 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 30 57) 0 2 0 1 48
      masks030 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[48]!.signs[1]! = 1
    rw [holo_signs_code048]
    decide
  · exact Or.inl rfl

theorem holo_row_code048_index002 :
    HoloNaturalRow directData (48 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 48 2 1639 (sortPair 31 58) 1
  · change directData.holoMaps[48]!.pairNumbers[2]! = 1639
    rw [holo_numbers_code048]
    decide
  · exact row_decode_of_list_query directData 1639 (sortPair 31 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 31 58) 8 2 8 1 48
      masks031 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[48]!.signs[2]! = 1
    rw [holo_signs_code048]
    decide
  · exact Or.inl rfl

theorem holo_row_code048_index003 :
    HoloNaturalRow directData (48 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 48 3 1675 (sortPair 32 59) 1
  · change directData.holoMaps[48]!.pairNumbers[3]! = 1675
    rw [holo_numbers_code048]
    decide
  · exact row_decode_of_list_query directData 1675 (sortPair 32 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 32 59) 8 10 8 9 48
      masks032 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[48]!.signs[3]! = 1
    rw [holo_signs_code048]
    decide
  · exact Or.inl rfl

theorem holo_row_code048_index004 :
    HoloNaturalRow directData (48 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 48 4 1710 (sortPair 33 60) 1
  · change directData.holoMaps[48]!.pairNumbers[4]! = 1710
    rw [holo_numbers_code048]
    decide
  · exact row_decode_of_list_query directData 1710 (sortPair 33 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 33 60) 0 10 0 9 48
      masks033 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[48]!.signs[4]! = 1
    rw [holo_signs_code048]
    decide
  · exact Or.inl rfl

theorem holo_row_code048_index005 :
    HoloNaturalRow directData (48 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 48 5 1744 (sortPair 34 61) 1
  · change directData.holoMaps[48]!.pairNumbers[5]! = 1744
    rw [holo_numbers_code048]
    decide
  · exact row_decode_of_list_query directData 1744 (sortPair 34 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 34 61) 4 2 4 1 48
      masks034 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[48]!.signs[5]! = 1
    rw [holo_signs_code048]
    decide
  · exact Or.inl rfl

theorem holo_row_code048_index006 :
    HoloNaturalRow directData (48 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 48 6 1777 (sortPair 35 62) 1
  · change directData.holoMaps[48]!.pairNumbers[6]! = 1777
    rw [holo_numbers_code048]
    decide
  · exact row_decode_of_list_query directData 1777 (sortPair 35 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 35 62) 4 6 4 5 48
      masks035 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[48]!.signs[6]! = 1
    rw [holo_signs_code048]
    decide
  · exact Or.inl rfl

theorem holo_row_code048_index007 :
    HoloNaturalRow directData (48 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 48 7 1809 (sortPair 36 63) 1
  · change directData.holoMaps[48]!.pairNumbers[7]! = 1809
    rw [holo_numbers_code048]
    decide
  · exact row_decode_of_list_query directData 1809 (sortPair 36 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 36 63) 0 6 0 5 48
      masks036 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[48]!.signs[7]! = 1
    rw [holo_signs_code048]
    decide
  · exact Or.inl rfl

theorem holo_row_code048_index008 :
    HoloNaturalRow directData (48 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 48 8 1329 (sortPair 23 64) (-1)
  · change directData.holoMaps[48]!.pairNumbers[8]! = 1329
    rw [holo_numbers_code048]
    decide
  · exact row_decode_of_list_query directData 1329 (sortPair 23 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 23 64) 2 2 2 1 48
      masks023 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[48]!.signs[8]! = (-1)
    rw [holo_signs_code048]
    decide
  · exact Or.inr rfl

theorem holo_row_code048_index009 :
    HoloNaturalRow directData (48 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 48 9 1001 (sortPair 16 65) (-1)
  · change directData.holoMaps[48]!.pairNumbers[9]! = 1001
    rw [holo_numbers_code048]
    decide
  · exact row_decode_of_list_query directData 1001 (sortPair 16 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 16 65) 2 0 2 3 48
      masks016 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[48]!.signs[9]! = (-1)
    rw [holo_signs_code048]
    decide
  · exact Or.inr rfl

theorem holo_row_code048_index010 :
    HoloNaturalRow directData (48 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 48 10 2048 (sortPair 46 47) (-1)
  · change directData.holoMaps[48]!.pairNumbers[10]! = 2048
    rw [holo_numbers_code048]
    decide
  · exact row_decode_of_list_query directData 2048 (sortPair 46 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 46 47) 1 2 1 1 48
      masks046 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[48]!.signs[10]! = (-1)
    rw [holo_signs_code048]
    decide
  · exact Or.inr rfl

theorem holo_row_code048_index011 :
    HoloNaturalRow directData (48 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 48 11 1832 (sortPair 37 56) (-1)
  · change directData.holoMaps[48]!.pairNumbers[11]! = 1832
    rw [holo_numbers_code048]
    decide
  · exact row_decode_of_list_query directData 1832 (sortPair 37 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 37 56) 1 0 1 3 48
      masks037 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[48]!.signs[11]! = (-1)
    rw [holo_signs_code048]
    decide
  · exact Or.inr rfl

theorem holo_row_code048_index012 :
    HoloNaturalRow directData (48 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 48 12 2013 (sortPair 44 55) 1
  · change directData.holoMaps[48]!.pairNumbers[12]! = 2013
    rw [holo_numbers_code048]
    decide
  · exact row_decode_of_list_query directData 2013 (sortPair 44 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 44 55) 3 0 3 3 48
      masks044 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[48]!.signs[12]! = 1
    rw [holo_signs_code048]
    decide
  · exact Or.inl rfl

theorem holo_row_code048_index013 :
    HoloNaturalRow directData (48 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 48 13 2034 (sortPair 45 54) 1
  · change directData.holoMaps[48]!.pairNumbers[13]! = 2034
    rw [holo_numbers_code048]
    decide
  · exact row_decode_of_list_query directData 2034 (sortPair 45 54) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 45 54) 3 2 3 1 48
      masks045 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[48]!.signs[13]! = 1
    rw [holo_signs_code048]
    decide
  · exact Or.inl rfl

theorem holo_rows_code048 :
    ∀ i : Fin ((holoCoordinates directData).gram 48).dimension,
      HoloRowSound directData (48 : Fin 256) i := by
  apply holo_rows_of_natural directData 48 14 holo_dimension_code048
  intro j
  fin_cases j
  · exact holo_row_code048_index000
  · exact holo_row_code048_index001
  · exact holo_row_code048_index002
  · exact holo_row_code048_index003
  · exact holo_row_code048_index004
  · exact holo_row_code048_index005
  · exact holo_row_code048_index006
  · exact holo_row_code048_index007
  · exact holo_row_code048_index008
  · exact holo_row_code048_index009
  · exact holo_row_code048_index010
  · exact holo_row_code048_index011
  · exact holo_row_code048_index012
  · exact holo_row_code048_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code048_index000 :
    MixedNaturalRow directData (48 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 48 0 66 (0,66) 1
  · change directData.mixedMaps[48]!.pairNumbers[0]! = 66
    rw [mixed_numbers_code048]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (0,66) 0 0 0 3 48
      masks000 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[48]!.signs[0]! = 1
    rw [mixed_signs_code048]
    decide
  · exact Or.inl rfl

theorem mixed_row_code048_index001 :
    MixedNaturalRow directData (48 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 48 1 2067 (30,57) 1
  · change directData.mixedMaps[48]!.pairNumbers[1]! = 2067
    rw [mixed_numbers_code048]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (30,57) 0 2 0 1 48
      masks030 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[48]!.signs[1]! = 1
    rw [mixed_signs_code048]
    decide
  · exact Or.inl rfl

theorem mixed_row_code048_index002 :
    MixedNaturalRow directData (48 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 48 2 2135 (31,58) 1
  · change directData.mixedMaps[48]!.pairNumbers[2]! = 2135
    rw [mixed_numbers_code048]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (31,58) 8 2 8 1 48
      masks031 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[48]!.signs[2]! = 1
    rw [mixed_signs_code048]
    decide
  · exact Or.inl rfl

theorem mixed_row_code048_index003 :
    MixedNaturalRow directData (48 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 48 3 2203 (32,59) 1
  · change directData.mixedMaps[48]!.pairNumbers[3]! = 2203
    rw [mixed_numbers_code048]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (32,59) 8 10 8 9 48
      masks032 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[48]!.signs[3]! = 1
    rw [mixed_signs_code048]
    decide
  · exact Or.inl rfl

theorem mixed_row_code048_index004 :
    MixedNaturalRow directData (48 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 48 4 2271 (33,60) 1
  · change directData.mixedMaps[48]!.pairNumbers[4]! = 2271
    rw [mixed_numbers_code048]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (33,60) 0 10 0 9 48
      masks033 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[48]!.signs[4]! = 1
    rw [mixed_signs_code048]
    decide
  · exact Or.inl rfl

theorem mixed_row_code048_index005 :
    MixedNaturalRow directData (48 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 48 5 2339 (34,61) 1
  · change directData.mixedMaps[48]!.pairNumbers[5]! = 2339
    rw [mixed_numbers_code048]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (34,61) 4 2 4 1 48
      masks034 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[48]!.signs[5]! = 1
    rw [mixed_signs_code048]
    decide
  · exact Or.inl rfl

theorem mixed_row_code048_index006 :
    MixedNaturalRow directData (48 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 48 6 2407 (35,62) 1
  · change directData.mixedMaps[48]!.pairNumbers[6]! = 2407
    rw [mixed_numbers_code048]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (35,62) 4 6 4 5 48
      masks035 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[48]!.signs[6]! = 1
    rw [mixed_signs_code048]
    decide
  · exact Or.inl rfl

theorem mixed_row_code048_index007 :
    MixedNaturalRow directData (48 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 48 7 2475 (36,63) 1
  · change directData.mixedMaps[48]!.pairNumbers[7]! = 2475
    rw [mixed_numbers_code048]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (36,63) 0 6 0 5 48
      masks036 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[48]!.signs[7]! = 1
    rw [mixed_signs_code048]
    decide
  · exact Or.inl rfl

theorem mixed_row_code048_index008 :
    MixedNaturalRow directData (48 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 48 8 1605 (23,64) (-1)
  · change directData.mixedMaps[48]!.pairNumbers[8]! = 1605
    rw [mixed_numbers_code048]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (23,64) 2 2 2 1 48
      masks023 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[48]!.signs[8]! = (-1)
    rw [mixed_signs_code048]
    decide
  · exact Or.inr rfl

theorem mixed_row_code048_index009 :
    MixedNaturalRow directData (48 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 48 9 1137 (16,65) (-1)
  · change directData.mixedMaps[48]!.pairNumbers[9]! = 1137
    rw [mixed_numbers_code048]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (16,65) 2 0 2 3 48
      masks016 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[48]!.signs[9]! = (-1)
    rw [mixed_signs_code048]
    decide
  · exact Or.inr rfl

theorem mixed_row_code048_index010 :
    MixedNaturalRow directData (48 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 48 10 3849 (57,30) 1
  · change directData.mixedMaps[48]!.pairNumbers[10]! = 3849
    rw [mixed_numbers_code048]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (57,30) 0 1 0 2 48
      masks057 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[48]!.signs[10]! = 1
    rw [mixed_signs_code048]
    decide
  · exact Or.inl rfl

theorem mixed_row_code048_index011 :
    MixedNaturalRow directData (48 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 48 11 3917 (58,31) 1
  · change directData.mixedMaps[48]!.pairNumbers[11]! = 3917
    rw [mixed_numbers_code048]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (58,31) 8 1 8 2 48
      masks058 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[48]!.signs[11]! = 1
    rw [mixed_signs_code048]
    decide
  · exact Or.inl rfl

theorem mixed_row_code048_index012 :
    MixedNaturalRow directData (48 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 48 12 3985 (59,32) 1
  · change directData.mixedMaps[48]!.pairNumbers[12]! = 3985
    rw [mixed_numbers_code048]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (59,32) 8 9 8 10 48
      masks059 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[48]!.signs[12]! = 1
    rw [mixed_signs_code048]
    decide
  · exact Or.inl rfl

theorem mixed_row_code048_index013 :
    MixedNaturalRow directData (48 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 48 13 4053 (60,33) 1
  · change directData.mixedMaps[48]!.pairNumbers[13]! = 4053
    rw [mixed_numbers_code048]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (60,33) 0 9 0 10 48
      masks060 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[48]!.signs[13]! = 1
    rw [mixed_signs_code048]
    decide
  · exact Or.inl rfl

theorem mixed_row_code048_index014 :
    MixedNaturalRow directData (48 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 48 14 4121 (61,34) 1
  · change directData.mixedMaps[48]!.pairNumbers[14]! = 4121
    rw [mixed_numbers_code048]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (61,34) 4 1 4 2 48
      masks061 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[48]!.signs[14]! = 1
    rw [mixed_signs_code048]
    decide
  · exact Or.inl rfl

theorem mixed_row_code048_index015 :
    MixedNaturalRow directData (48 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 48 15 4189 (62,35) 1
  · change directData.mixedMaps[48]!.pairNumbers[15]! = 4189
    rw [mixed_numbers_code048]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (62,35) 4 5 4 6 48
      masks062 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[48]!.signs[15]! = 1
    rw [mixed_signs_code048]
    decide
  · exact Or.inl rfl

theorem mixed_row_code048_index016 :
    MixedNaturalRow directData (48 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 48 16 4257 (63,36) 1
  · change directData.mixedMaps[48]!.pairNumbers[16]! = 4257
    rw [mixed_numbers_code048]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (63,36) 0 5 0 6 48
      masks063 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[48]!.signs[16]! = 1
    rw [mixed_signs_code048]
    decide
  · exact Or.inl rfl

theorem mixed_row_code048_index017 :
    MixedNaturalRow directData (48 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 48 17 4422 (66,0) 1
  · change directData.mixedMaps[48]!.pairNumbers[17]! = 4422
    rw [mixed_numbers_code048]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (66,0) 0 3 0 0 48
      masks066 masks000 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[48]!.signs[17]! = 1
    rw [mixed_signs_code048]
    decide
  · exact Or.inl rfl

theorem mixed_row_code048_index018 :
    MixedNaturalRow directData (48 : Fin 256) 18 := by
  apply mixed_natural_row_of_queries directData 48 18 4371 (65,16) (-1)
  · change directData.mixedMaps[48]!.pairNumbers[18]! = 4371
    rw [mixed_numbers_code048]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (65,16) 2 3 2 0 48
      masks065 masks016 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[48]!.signs[18]! = (-1)
    rw [mixed_signs_code048]
    decide
  · exact Or.inr rfl

theorem mixed_row_code048_index019 :
    MixedNaturalRow directData (48 : Fin 256) 19 := by
  apply mixed_natural_row_of_queries directData 48 19 4311 (64,23) (-1)
  · change directData.mixedMaps[48]!.pairNumbers[19]! = 4311
    rw [mixed_numbers_code048]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (64,23) 2 1 2 2 48
      masks064 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[48]!.signs[19]! = (-1)
    rw [mixed_signs_code048]
    decide
  · exact Or.inr rfl

theorem mixed_row_code048_index020 :
    MixedNaturalRow directData (48 : Fin 256) 20 := by
  apply mixed_natural_row_of_queries directData 48 20 3195 (47,46) (-1)
  · change directData.mixedMaps[48]!.pairNumbers[20]! = 3195
    rw [mixed_numbers_code048]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (47,46) 1 1 1 2 48
      masks047 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[48]!.signs[20]! = (-1)
    rw [mixed_signs_code048]
    decide
  · exact Or.inr rfl

theorem mixed_row_code048_index021 :
    MixedNaturalRow directData (48 : Fin 256) 21 := by
  apply mixed_natural_row_of_queries directData 48 21 3789 (56,37) (-1)
  · change directData.mixedMaps[48]!.pairNumbers[21]! = 3789
    rw [mixed_numbers_code048]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (56,37) 1 3 1 0 48
      masks056 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[48]!.signs[21]! = (-1)
    rw [mixed_signs_code048]
    decide
  · exact Or.inr rfl

theorem mixed_row_code048_index022 :
    MixedNaturalRow directData (48 : Fin 256) 22 := by
  apply mixed_natural_row_of_queries directData 48 22 3729 (55,44) 1
  · change directData.mixedMaps[48]!.pairNumbers[22]! = 3729
    rw [mixed_numbers_code048]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (55,44) 3 3 3 0 48
      masks055 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[48]!.signs[22]! = 1
    rw [mixed_signs_code048]
    decide
  · exact Or.inl rfl

theorem mixed_row_code048_index023 :
    MixedNaturalRow directData (48 : Fin 256) 23 := by
  apply mixed_natural_row_of_queries directData 48 23 3663 (54,45) 1
  · change directData.mixedMaps[48]!.pairNumbers[23]! = 3663
    rw [mixed_numbers_code048]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (54,45) 3 1 3 2 48
      masks054 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[48]!.signs[23]! = 1
    rw [mixed_signs_code048]
    decide
  · exact Or.inl rfl

theorem mixed_row_code048_index024 :
    MixedNaturalRow directData (48 : Fin 256) 24 := by
  apply mixed_natural_row_of_queries directData 48 24 2535 (37,56) (-1)
  · change directData.mixedMaps[48]!.pairNumbers[24]! = 2535
    rw [mixed_numbers_code048]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (37,56) 1 0 1 3 48
      masks037 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[48]!.signs[24]! = (-1)
    rw [mixed_signs_code048]
    decide
  · exact Or.inr rfl

theorem mixed_row_code048_index025 :
    MixedNaturalRow directData (48 : Fin 256) 25 := by
  apply mixed_natural_row_of_queries directData 48 25 3129 (46,47) (-1)
  · change directData.mixedMaps[48]!.pairNumbers[25]! = 3129
    rw [mixed_numbers_code048]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (46,47) 1 2 1 1 48
      masks046 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[48]!.signs[25]! = (-1)
    rw [mixed_signs_code048]
    decide
  · exact Or.inr rfl

theorem mixed_row_code048_index026 :
    MixedNaturalRow directData (48 : Fin 256) 26 := by
  apply mixed_natural_row_of_queries directData 48 26 3069 (45,54) 1
  · change directData.mixedMaps[48]!.pairNumbers[26]! = 3069
    rw [mixed_numbers_code048]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (45,54) 3 2 3 1 48
      masks045 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[48]!.signs[26]! = 1
    rw [mixed_signs_code048]
    decide
  · exact Or.inl rfl

theorem mixed_row_code048_index027 :
    MixedNaturalRow directData (48 : Fin 256) 27 := by
  apply mixed_natural_row_of_queries directData 48 27 3003 (44,55) 1
  · change directData.mixedMaps[48]!.pairNumbers[27]! = 3003
    rw [mixed_numbers_code048]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (44,55) 3 0 3 3 48
      masks044 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[48]!.signs[27]! = 1
    rw [mixed_signs_code048]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code048 :
    ∀ i : Fin ((mixedCoordinates directData).gram 48).dimension,
      MixedRowSound directData (48 : Fin 256) i := by
  apply mixed_rows_of_natural directData 48 28 mixed_dimension_code048
  intro j
  fin_cases j
  · exact mixed_row_code048_index000
  · exact mixed_row_code048_index001
  · exact mixed_row_code048_index002
  · exact mixed_row_code048_index003
  · exact mixed_row_code048_index004
  · exact mixed_row_code048_index005
  · exact mixed_row_code048_index006
  · exact mixed_row_code048_index007
  · exact mixed_row_code048_index008
  · exact mixed_row_code048_index009
  · exact mixed_row_code048_index010
  · exact mixed_row_code048_index011
  · exact mixed_row_code048_index012
  · exact mixed_row_code048_index013
  · exact mixed_row_code048_index014
  · exact mixed_row_code048_index015
  · exact mixed_row_code048_index016
  · exact mixed_row_code048_index017
  · exact mixed_row_code048_index018
  · exact mixed_row_code048_index019
  · exact mixed_row_code048_index020
  · exact mixed_row_code048_index021
  · exact mixed_row_code048_index022
  · exact mixed_row_code048_index023
  · exact mixed_row_code048_index024
  · exact mixed_row_code048_index025
  · exact mixed_row_code048_index026
  · exact mixed_row_code048_index027

end PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data
