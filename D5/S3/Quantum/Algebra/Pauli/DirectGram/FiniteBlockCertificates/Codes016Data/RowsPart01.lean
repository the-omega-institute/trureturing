/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/RowsPart01
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/RowsPart01.holo_row_code019_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes016Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code019_index000 :
    HoloNaturalRow directData (19 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 19 0 54 (sortPair 0 54) 1
  · change directData.holoMaps[19]!.pairNumbers[0]! = 54
    rw [holo_numbers_code019]
    decide
  · exact row_decode_of_list_query directData 54 (sortPair 0 54) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 54) 0 0 3 1 19
      masks000 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[19]!.signs[0]! = 1
    rw [holo_signs_code019]
    decide
  · exact Or.inl rfl

theorem holo_row_code019_index001 :
    HoloNaturalRow directData (19 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 19 1 983 (sortPair 16 47) 1
  · change directData.holoMaps[19]!.pairNumbers[1]! = 983
    rw [holo_numbers_code019]
    decide
  · exact row_decode_of_list_query directData 983 (sortPair 16 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 16 47) 2 0 1 1 19
      masks016 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[19]!.signs[1]! = 1
    rw [holo_signs_code019]
    decide
  · exact Or.inl rfl

theorem holo_row_code019_index002 :
    HoloNaturalRow directData (19 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 19 2 1034 (sortPair 17 48) 1
  · change directData.holoMaps[19]!.pairNumbers[2]! = 1034
    rw [holo_numbers_code019]
    decide
  · exact row_decode_of_list_query directData 1034 (sortPair 17 48) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 17 48) 10 0 9 1 19
      masks017 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[19]!.signs[2]! = 1
    rw [holo_signs_code019]
    decide
  · exact Or.inl rfl

theorem holo_row_code019_index003 :
    HoloNaturalRow directData (19 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 19 3 1084 (sortPair 18 49) 1
  · change directData.holoMaps[19]!.pairNumbers[3]! = 1084
    rw [holo_numbers_code019]
    decide
  · exact row_decode_of_list_query directData 1084 (sortPair 18 49) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 18 49) 10 8 9 9 19
      masks018 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[19]!.signs[3]! = 1
    rw [holo_signs_code019]
    decide
  · exact Or.inl rfl

theorem holo_row_code019_index004 :
    HoloNaturalRow directData (19 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 19 4 1133 (sortPair 19 50) 1
  · change directData.holoMaps[19]!.pairNumbers[4]! = 1133
    rw [holo_numbers_code019]
    decide
  · exact row_decode_of_list_query directData 1133 (sortPair 19 50) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 19 50) 2 8 1 9 19
      masks019 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[19]!.signs[4]! = 1
    rw [holo_signs_code019]
    decide
  · exact Or.inl rfl

theorem holo_row_code019_index005 :
    HoloNaturalRow directData (19 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 19 5 1181 (sortPair 20 51) 1
  · change directData.holoMaps[19]!.pairNumbers[5]! = 1181
    rw [holo_numbers_code019]
    decide
  · exact row_decode_of_list_query directData 1181 (sortPair 20 51) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 20 51) 6 0 5 1 19
      masks020 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[19]!.signs[5]! = 1
    rw [holo_signs_code019]
    decide
  · exact Or.inl rfl

theorem holo_row_code019_index006 :
    HoloNaturalRow directData (19 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 19 6 1228 (sortPair 21 52) 1
  · change directData.holoMaps[19]!.pairNumbers[6]! = 1228
    rw [holo_numbers_code019]
    decide
  · exact row_decode_of_list_query directData 1228 (sortPair 21 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 21 52) 6 4 5 5 19
      masks021 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[19]!.signs[6]! = 1
    rw [holo_signs_code019]
    decide
  · exact Or.inl rfl

theorem holo_row_code019_index007 :
    HoloNaturalRow directData (19 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 19 7 1274 (sortPair 22 53) 1
  · change directData.holoMaps[19]!.pairNumbers[7]! = 1274
    rw [holo_numbers_code019]
    decide
  · exact row_decode_of_list_query directData 1274 (sortPair 22 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 22 53) 2 4 1 5 19
      masks022 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[19]!.signs[7]! = 1
    rw [holo_signs_code019]
    decide
  · exact Or.inl rfl

theorem holo_row_code019_index008 :
    HoloNaturalRow directData (19 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 19 8 1321 (sortPair 23 56) 1
  · change directData.holoMaps[19]!.pairNumbers[8]! = 1321
    rw [holo_numbers_code019]
    decide
  · exact row_decode_of_list_query directData 1321 (sortPair 23 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 23 56) 2 2 1 3 19
      masks023 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[19]!.signs[8]! = 1
    rw [holo_signs_code019]
    decide
  · exact Or.inl rfl

theorem holo_row_code019_index009 :
    HoloNaturalRow directData (19 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 19 9 1600 (sortPair 30 55) 1
  · change directData.holoMaps[19]!.pairNumbers[9]! = 1600
    rw [holo_numbers_code019]
    decide
  · exact row_decode_of_list_query directData 1600 (sortPair 30 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 30 55) 0 2 3 3 19
      masks030 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[19]!.signs[9]! = 1
    rw [holo_signs_code019]
    decide
  · exact Or.inl rfl

theorem holo_row_code019_index010 :
    HoloNaturalRow directData (19 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 19 10 1840 (sortPair 37 64) (-1)
  · change directData.holoMaps[19]!.pairNumbers[10]! = 1840
    rw [holo_numbers_code019]
    decide
  · exact row_decode_of_list_query directData 1840 (sortPair 37 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 37 64) 1 0 2 1 19
      masks037 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[19]!.signs[10]! = (-1)
    rw [holo_signs_code019]
    decide
  · exact Or.inr rfl

theorem holo_row_code019_index011 :
    HoloNaturalRow directData (19 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 19 11 2015 (sortPair 44 57) (-1)
  · change directData.holoMaps[19]!.pairNumbers[11]! = 2015
    rw [holo_numbers_code019]
    decide
  · exact row_decode_of_list_query directData 2015 (sortPair 44 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 44 57) 3 0 0 1 19
      masks044 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[19]!.signs[11]! = (-1)
    rw [holo_signs_code019]
    decide
  · exact Or.inr rfl

theorem holo_row_code019_index012 :
    HoloNaturalRow directData (19 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 19 12 2046 (sortPair 45 66) (-1)
  · change directData.holoMaps[19]!.pairNumbers[12]! = 2046
    rw [holo_numbers_code019]
    decide
  · exact row_decode_of_list_query directData 2046 (sortPair 45 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 45 66) 3 2 0 3 19
      masks045 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[19]!.signs[12]! = (-1)
    rw [holo_signs_code019]
    decide
  · exact Or.inr rfl

theorem holo_row_code019_index013 :
    HoloNaturalRow directData (19 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 19 13 2066 (sortPair 46 65) (-1)
  · change directData.holoMaps[19]!.pairNumbers[13]! = 2066
    rw [holo_numbers_code019]
    decide
  · exact row_decode_of_list_query directData 2066 (sortPair 46 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 46 65) 1 2 2 3 19
      masks046 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[19]!.signs[13]! = (-1)
    rw [holo_signs_code019]
    decide
  · exact Or.inr rfl

theorem holo_rows_code019 :
    ∀ i : Fin ((holoCoordinates directData).gram 19).dimension,
      HoloRowSound directData (19 : Fin 256) i := by
  apply holo_rows_of_natural directData 19 14 holo_dimension_code019
  intro j
  fin_cases j
  · exact holo_row_code019_index000
  · exact holo_row_code019_index001
  · exact holo_row_code019_index002
  · exact holo_row_code019_index003
  · exact holo_row_code019_index004
  · exact holo_row_code019_index005
  · exact holo_row_code019_index006
  · exact holo_row_code019_index007
  · exact holo_row_code019_index008
  · exact holo_row_code019_index009
  · exact holo_row_code019_index010
  · exact holo_row_code019_index011
  · exact holo_row_code019_index012
  · exact holo_row_code019_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code019_index000 :
    MixedNaturalRow directData (19 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 19 0 54 (0,54) 1
  · change directData.mixedMaps[19]!.pairNumbers[0]! = 54
    rw [mixed_numbers_code019]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (0,54) 0 0 3 1 19
      masks000 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[19]!.signs[0]! = 1
    rw [mixed_signs_code019]
    decide
  · exact Or.inl rfl

theorem mixed_row_code019_index001 :
    MixedNaturalRow directData (19 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 19 1 1119 (16,47) 1
  · change directData.mixedMaps[19]!.pairNumbers[1]! = 1119
    rw [mixed_numbers_code019]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (16,47) 2 0 1 1 19
      masks016 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[19]!.signs[1]! = 1
    rw [mixed_signs_code019]
    decide
  · exact Or.inl rfl

theorem mixed_row_code019_index002 :
    MixedNaturalRow directData (19 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 19 2 1187 (17,48) 1
  · change directData.mixedMaps[19]!.pairNumbers[2]! = 1187
    rw [mixed_numbers_code019]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (17,48) 10 0 9 1 19
      masks017 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[19]!.signs[2]! = 1
    rw [mixed_signs_code019]
    decide
  · exact Or.inl rfl

theorem mixed_row_code019_index003 :
    MixedNaturalRow directData (19 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 19 3 1255 (18,49) 1
  · change directData.mixedMaps[19]!.pairNumbers[3]! = 1255
    rw [mixed_numbers_code019]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (18,49) 10 8 9 9 19
      masks018 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[19]!.signs[3]! = 1
    rw [mixed_signs_code019]
    decide
  · exact Or.inl rfl

theorem mixed_row_code019_index004 :
    MixedNaturalRow directData (19 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 19 4 1323 (19,50) 1
  · change directData.mixedMaps[19]!.pairNumbers[4]! = 1323
    rw [mixed_numbers_code019]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (19,50) 2 8 1 9 19
      masks019 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[19]!.signs[4]! = 1
    rw [mixed_signs_code019]
    decide
  · exact Or.inl rfl

theorem mixed_row_code019_index005 :
    MixedNaturalRow directData (19 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 19 5 1391 (20,51) 1
  · change directData.mixedMaps[19]!.pairNumbers[5]! = 1391
    rw [mixed_numbers_code019]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (20,51) 6 0 5 1 19
      masks020 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[19]!.signs[5]! = 1
    rw [mixed_signs_code019]
    decide
  · exact Or.inl rfl

theorem mixed_row_code019_index006 :
    MixedNaturalRow directData (19 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 19 6 1459 (21,52) 1
  · change directData.mixedMaps[19]!.pairNumbers[6]! = 1459
    rw [mixed_numbers_code019]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (21,52) 6 4 5 5 19
      masks021 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[19]!.signs[6]! = 1
    rw [mixed_signs_code019]
    decide
  · exact Or.inl rfl

theorem mixed_row_code019_index007 :
    MixedNaturalRow directData (19 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 19 7 1527 (22,53) 1
  · change directData.mixedMaps[19]!.pairNumbers[7]! = 1527
    rw [mixed_numbers_code019]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (22,53) 2 4 1 5 19
      masks022 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[19]!.signs[7]! = 1
    rw [mixed_signs_code019]
    decide
  · exact Or.inl rfl

theorem mixed_row_code019_index008 :
    MixedNaturalRow directData (19 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 19 8 1597 (23,56) 1
  · change directData.mixedMaps[19]!.pairNumbers[8]! = 1597
    rw [mixed_numbers_code019]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (23,56) 2 2 1 3 19
      masks023 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[19]!.signs[8]! = 1
    rw [mixed_signs_code019]
    decide
  · exact Or.inl rfl

theorem mixed_row_code019_index009 :
    MixedNaturalRow directData (19 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 19 9 2065 (30,55) 1
  · change directData.mixedMaps[19]!.pairNumbers[9]! = 2065
    rw [mixed_numbers_code019]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (30,55) 0 2 3 3 19
      masks030 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[19]!.signs[9]! = 1
    rw [mixed_signs_code019]
    decide
  · exact Or.inl rfl

theorem mixed_row_code019_index010 :
    MixedNaturalRow directData (19 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 19 10 3165 (47,16) 1
  · change directData.mixedMaps[19]!.pairNumbers[10]! = 3165
    rw [mixed_numbers_code019]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (47,16) 1 1 2 0 19
      masks047 masks016 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[19]!.signs[10]! = 1
    rw [mixed_signs_code019]
    decide
  · exact Or.inl rfl

theorem mixed_row_code019_index011 :
    MixedNaturalRow directData (19 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 19 11 3233 (48,17) 1
  · change directData.mixedMaps[19]!.pairNumbers[11]! = 3233
    rw [mixed_numbers_code019]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (48,17) 9 1 10 0 19
      masks048 masks017 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[19]!.signs[11]! = 1
    rw [mixed_signs_code019]
    decide
  · exact Or.inl rfl

theorem mixed_row_code019_index012 :
    MixedNaturalRow directData (19 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 19 12 3301 (49,18) 1
  · change directData.mixedMaps[19]!.pairNumbers[12]! = 3301
    rw [mixed_numbers_code019]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (49,18) 9 9 10 8 19
      masks049 masks018 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[19]!.signs[12]! = 1
    rw [mixed_signs_code019]
    decide
  · exact Or.inl rfl

theorem mixed_row_code019_index013 :
    MixedNaturalRow directData (19 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 19 13 3369 (50,19) 1
  · change directData.mixedMaps[19]!.pairNumbers[13]! = 3369
    rw [mixed_numbers_code019]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (50,19) 1 9 2 8 19
      masks050 masks019 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[19]!.signs[13]! = 1
    rw [mixed_signs_code019]
    decide
  · exact Or.inl rfl

theorem mixed_row_code019_index014 :
    MixedNaturalRow directData (19 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 19 14 3437 (51,20) 1
  · change directData.mixedMaps[19]!.pairNumbers[14]! = 3437
    rw [mixed_numbers_code019]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (51,20) 5 1 6 0 19
      masks051 masks020 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[19]!.signs[14]! = 1
    rw [mixed_signs_code019]
    decide
  · exact Or.inl rfl

theorem mixed_row_code019_index015 :
    MixedNaturalRow directData (19 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 19 15 3505 (52,21) 1
  · change directData.mixedMaps[19]!.pairNumbers[15]! = 3505
    rw [mixed_numbers_code019]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (52,21) 5 5 6 4 19
      masks052 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[19]!.signs[15]! = 1
    rw [mixed_signs_code019]
    decide
  · exact Or.inl rfl

theorem mixed_row_code019_index016 :
    MixedNaturalRow directData (19 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 19 16 3573 (53,22) 1
  · change directData.mixedMaps[19]!.pairNumbers[16]! = 3573
    rw [mixed_numbers_code019]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (53,22) 1 5 2 4 19
      masks053 masks022 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[19]!.signs[16]! = 1
    rw [mixed_signs_code019]
    decide
  · exact Or.inl rfl

theorem mixed_row_code019_index017 :
    MixedNaturalRow directData (19 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 19 17 3618 (54,0) 1
  · change directData.mixedMaps[19]!.pairNumbers[17]! = 3618
    rw [mixed_numbers_code019]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (54,0) 3 1 0 0 19
      masks054 masks000 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[19]!.signs[17]! = 1
    rw [mixed_signs_code019]
    decide
  · exact Or.inl rfl

theorem mixed_row_code019_index018 :
    MixedNaturalRow directData (19 : Fin 256) 18 := by
  apply mixed_natural_row_of_queries directData 19 18 3715 (55,30) 1
  · change directData.mixedMaps[19]!.pairNumbers[18]! = 3715
    rw [mixed_numbers_code019]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (55,30) 3 3 0 2 19
      masks055 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[19]!.signs[18]! = 1
    rw [mixed_signs_code019]
    decide
  · exact Or.inl rfl

theorem mixed_row_code019_index019 :
    MixedNaturalRow directData (19 : Fin 256) 19 := by
  apply mixed_natural_row_of_queries directData 19 19 3775 (56,23) 1
  · change directData.mixedMaps[19]!.pairNumbers[19]! = 3775
    rw [mixed_numbers_code019]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (56,23) 1 3 2 2 19
      masks056 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[19]!.signs[19]! = 1
    rw [mixed_signs_code019]
    decide
  · exact Or.inl rfl

theorem mixed_row_code019_index020 :
    MixedNaturalRow directData (19 : Fin 256) 20 := by
  apply mixed_natural_row_of_queries directData 19 20 2543 (37,64) (-1)
  · change directData.mixedMaps[19]!.pairNumbers[20]! = 2543
    rw [mixed_numbers_code019]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (37,64) 1 0 2 1 19
      masks037 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[19]!.signs[20]! = (-1)
    rw [mixed_signs_code019]
    decide
  · exact Or.inr rfl

theorem mixed_row_code019_index021 :
    MixedNaturalRow directData (19 : Fin 256) 21 := by
  apply mixed_natural_row_of_queries directData 19 21 3005 (44,57) (-1)
  · change directData.mixedMaps[19]!.pairNumbers[21]! = 3005
    rw [mixed_numbers_code019]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (44,57) 3 0 0 1 19
      masks044 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[19]!.signs[21]! = (-1)
    rw [mixed_signs_code019]
    decide
  · exact Or.inr rfl

theorem mixed_row_code019_index022 :
    MixedNaturalRow directData (19 : Fin 256) 22 := by
  apply mixed_natural_row_of_queries directData 19 22 3081 (45,66) (-1)
  · change directData.mixedMaps[19]!.pairNumbers[22]! = 3081
    rw [mixed_numbers_code019]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (45,66) 3 2 0 3 19
      masks045 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[19]!.signs[22]! = (-1)
    rw [mixed_signs_code019]
    decide
  · exact Or.inr rfl

theorem mixed_row_code019_index023 :
    MixedNaturalRow directData (19 : Fin 256) 23 := by
  apply mixed_natural_row_of_queries directData 19 23 3147 (46,65) (-1)
  · change directData.mixedMaps[19]!.pairNumbers[23]! = 3147
    rw [mixed_numbers_code019]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (46,65) 1 2 2 3 19
      masks046 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[19]!.signs[23]! = (-1)
    rw [mixed_signs_code019]
    decide
  · exact Or.inr rfl

theorem mixed_row_code019_index024 :
    MixedNaturalRow directData (19 : Fin 256) 24 := by
  apply mixed_natural_row_of_queries directData 19 24 3863 (57,44) (-1)
  · change directData.mixedMaps[19]!.pairNumbers[24]! = 3863
    rw [mixed_numbers_code019]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (57,44) 0 1 3 0 19
      masks057 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[19]!.signs[24]! = (-1)
    rw [mixed_signs_code019]
    decide
  · exact Or.inr rfl

theorem mixed_row_code019_index025 :
    MixedNaturalRow directData (19 : Fin 256) 25 := by
  apply mixed_natural_row_of_queries directData 19 25 4325 (64,37) (-1)
  · change directData.mixedMaps[19]!.pairNumbers[25]! = 4325
    rw [mixed_numbers_code019]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (64,37) 2 1 1 0 19
      masks064 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[19]!.signs[25]! = (-1)
    rw [mixed_signs_code019]
    decide
  · exact Or.inr rfl

theorem mixed_row_code019_index026 :
    MixedNaturalRow directData (19 : Fin 256) 26 := by
  apply mixed_natural_row_of_queries directData 19 26 4401 (65,46) (-1)
  · change directData.mixedMaps[19]!.pairNumbers[26]! = 4401
    rw [mixed_numbers_code019]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (65,46) 2 3 1 2 19
      masks065 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[19]!.signs[26]! = (-1)
    rw [mixed_signs_code019]
    decide
  · exact Or.inr rfl

theorem mixed_row_code019_index027 :
    MixedNaturalRow directData (19 : Fin 256) 27 := by
  apply mixed_natural_row_of_queries directData 19 27 4467 (66,45) (-1)
  · change directData.mixedMaps[19]!.pairNumbers[27]! = 4467
    rw [mixed_numbers_code019]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (66,45) 0 3 3 2 19
      masks066 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[19]!.signs[27]! = (-1)
    rw [mixed_signs_code019]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code019 :
    ∀ i : Fin ((mixedCoordinates directData).gram 19).dimension,
      MixedRowSound directData (19 : Fin 256) i := by
  apply mixed_rows_of_natural directData 19 28 mixed_dimension_code019
  intro j
  fin_cases j
  · exact mixed_row_code019_index000
  · exact mixed_row_code019_index001
  · exact mixed_row_code019_index002
  · exact mixed_row_code019_index003
  · exact mixed_row_code019_index004
  · exact mixed_row_code019_index005
  · exact mixed_row_code019_index006
  · exact mixed_row_code019_index007
  · exact mixed_row_code019_index008
  · exact mixed_row_code019_index009
  · exact mixed_row_code019_index010
  · exact mixed_row_code019_index011
  · exact mixed_row_code019_index012
  · exact mixed_row_code019_index013
  · exact mixed_row_code019_index014
  · exact mixed_row_code019_index015
  · exact mixed_row_code019_index016
  · exact mixed_row_code019_index017
  · exact mixed_row_code019_index018
  · exact mixed_row_code019_index019
  · exact mixed_row_code019_index020
  · exact mixed_row_code019_index021
  · exact mixed_row_code019_index022
  · exact mixed_row_code019_index023
  · exact mixed_row_code019_index024
  · exact mixed_row_code019_index025
  · exact mixed_row_code019_index026
  · exact mixed_row_code019_index027

end PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data
