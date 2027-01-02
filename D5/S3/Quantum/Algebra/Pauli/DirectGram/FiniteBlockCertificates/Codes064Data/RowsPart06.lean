/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/RowsPart06
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/RowsPart06.holo_row_code072_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes064Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code072_index000 :
    HoloNaturalRow directData (72 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 72 0 13 (sortPair 0 13) 1
  · change directData.holoMaps[72]!.pairNumbers[0]! = 13
    rw [holo_numbers_code072]
    decide
  · exact row_decode_of_list_query directData 13 (sortPair 0 13) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 13) 0 0 8 4 72
      masks000 masks013 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[72]!.signs[0]! = 1
    rw [holo_signs_code072]
    decide
  · exact Or.inl rfl

theorem holo_row_code072_index001 :
    HoloNaturalRow directData (72 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 72 1 78 (sortPair 1 12) 1
  · change directData.holoMaps[72]!.pairNumbers[1]! = 78
    rw [holo_numbers_code072]
    decide
  · exact row_decode_of_list_query directData 78 (sortPair 1 12) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 12) 8 0 0 4 72
      masks001 masks012 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[72]!.signs[1]! = 1
    rw [holo_signs_code072]
    decide
  · exact Or.inl rfl

theorem holo_row_code072_index002 :
    HoloNaturalRow directData (72 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 72 2 1008 (sortPair 17 22) 1
  · change directData.holoMaps[72]!.pairNumbers[2]! = 1008
    rw [holo_numbers_code072]
    decide
  · exact row_decode_of_list_query directData 1008 (sortPair 17 22) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 17 22) 10 0 2 4 72
      masks017 masks022 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[72]!.signs[2]! = 1
    rw [holo_signs_code072]
    decide
  · exact Or.inl rfl

theorem holo_row_code072_index003 :
    HoloNaturalRow directData (72 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 72 3 1337 (sortPair 24 29) 1
  · change directData.holoMaps[72]!.pairNumbers[3]! = 1337
    rw [holo_numbers_code072]
    decide
  · exact row_decode_of_list_query directData 1337 (sortPair 24 29) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 24 29) 10 2 2 6 72
      masks024 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[72]!.signs[3]! = 1
    rw [holo_signs_code072]
    decide
  · exact Or.inl rfl

theorem holo_row_code072_index004 :
    HoloNaturalRow directData (72 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 72 4 1617 (sortPair 31 36) 1
  · change directData.holoMaps[72]!.pairNumbers[4]! = 1617
    rw [holo_numbers_code072]
    decide
  · exact row_decode_of_list_query directData 1617 (sortPair 31 36) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 31 36) 8 2 0 6 72
      masks031 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[72]!.signs[4]! = 1
    rw [holo_signs_code072]
    decide
  · exact Or.inl rfl

theorem holo_row_code072_index005 :
    HoloNaturalRow directData (72 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 72 5 1848 (sortPair 38 43) 1
  · change directData.holoMaps[72]!.pairNumbers[5]! = 1848
    rw [holo_numbers_code072]
    decide
  · exact row_decode_of_list_query directData 1848 (sortPair 38 43) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 38 43) 9 0 1 4 72
      masks038 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[72]!.signs[5]! = 1
    rw [holo_signs_code072]
    decide
  · exact Or.inl rfl

theorem holo_row_code072_index006 :
    HoloNaturalRow directData (72 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 72 6 2093 (sortPair 48 53) 1
  · change directData.holoMaps[72]!.pairNumbers[6]! = 2093
    rw [holo_numbers_code072]
    decide
  · exact row_decode_of_list_query directData 2093 (sortPair 48 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 48 53) 9 1 1 5 72
      masks048 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[72]!.signs[6]! = 1
    rw [holo_signs_code072]
    decide
  · exact Or.inl rfl

theorem holo_row_code072_index007 :
    HoloNaturalRow directData (72 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 72 7 2238 (sortPair 58 63) 1
  · change directData.holoMaps[72]!.pairNumbers[7]! = 2238
    rw [holo_numbers_code072]
    decide
  · exact row_decode_of_list_query directData 2238 (sortPair 58 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 58 63) 8 1 0 5 72
      masks058 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[72]!.signs[7]! = 1
    rw [holo_signs_code072]
    decide
  · exact Or.inl rfl

theorem holo_row_code072_index008 :
    HoloNaturalRow directData (72 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 72 8 146 (sortPair 2 15) 1
  · change directData.holoMaps[72]!.pairNumbers[8]! = 146
    rw [holo_numbers_code072]
    decide
  · exact row_decode_of_list_query directData 146 (sortPair 2 15) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 15) 8 8 0 12 72
      masks002 masks015 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[72]!.signs[8]! = 1
    rw [holo_signs_code072]
    decide
  · exact Or.inl rfl

theorem holo_row_code072_index009 :
    HoloNaturalRow directData (72 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 72 9 209 (sortPair 3 14) 1
  · change directData.holoMaps[72]!.pairNumbers[9]! = 209
    rw [holo_numbers_code072]
    decide
  · exact row_decode_of_list_query directData 209 (sortPair 3 14) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 14) 0 8 8 12 72
      masks003 masks014 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[72]!.signs[9]! = 1
    rw [holo_signs_code072]
    decide
  · exact Or.inl rfl

theorem holo_row_code072_index010 :
    HoloNaturalRow directData (72 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 72 10 328 (sortPair 5 8) (-1)
  · change directData.holoMaps[72]!.pairNumbers[10]! = 328
    rw [holo_numbers_code072]
    decide
  · exact row_decode_of_list_query directData 328 (sortPair 5 8) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 8) 12 0 4 4 72
      masks005 masks008 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[72]!.signs[10]! = (-1)
    rw [holo_signs_code072]
    decide
  · exact Or.inr rfl

theorem holo_row_code072_index011 :
    HoloNaturalRow directData (72 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 72 11 267 (sortPair 4 9) (-1)
  · change directData.holoMaps[72]!.pairNumbers[11]! = 267
    rw [holo_numbers_code072]
    decide
  · exact row_decode_of_list_query directData 267 (sortPair 4 9) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 9) 4 0 12 4 72
      masks004 masks009 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[72]!.signs[11]! = (-1)
    rw [holo_signs_code072]
    decide
  · exact Or.inr rfl

theorem holo_row_code072_index012 :
    HoloNaturalRow directData (72 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 72 12 451 (sortPair 7 10) (-1)
  · change directData.holoMaps[72]!.pairNumbers[12]! = 451
    rw [holo_numbers_code072]
    decide
  · exact row_decode_of_list_query directData 451 (sortPair 7 10) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 10) 4 8 12 12 72
      masks007 masks010 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[72]!.signs[12]! = (-1)
    rw [holo_signs_code072]
    decide
  · exact Or.inr rfl

theorem holo_row_code072_index013 :
    HoloNaturalRow directData (72 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 72 13 392 (sortPair 6 11) (-1)
  · change directData.holoMaps[72]!.pairNumbers[13]! = 392
    rw [holo_numbers_code072]
    decide
  · exact row_decode_of_list_query directData 392 (sortPair 6 11) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 11) 12 8 4 12 72
      masks006 masks011 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[72]!.signs[13]! = (-1)
    rw [holo_signs_code072]
    decide
  · exact Or.inr rfl

theorem holo_rows_code072 :
    ∀ i : Fin ((holoCoordinates directData).gram 72).dimension,
      HoloRowSound directData (72 : Fin 256) i := by
  apply holo_rows_of_natural directData 72 14 holo_dimension_code072
  intro j
  fin_cases j
  · exact holo_row_code072_index000
  · exact holo_row_code072_index001
  · exact holo_row_code072_index002
  · exact holo_row_code072_index003
  · exact holo_row_code072_index004
  · exact holo_row_code072_index005
  · exact holo_row_code072_index006
  · exact holo_row_code072_index007
  · exact holo_row_code072_index008
  · exact holo_row_code072_index009
  · exact holo_row_code072_index010
  · exact holo_row_code072_index011
  · exact holo_row_code072_index012
  · exact holo_row_code072_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code072_index000 :
    MixedNaturalRow directData (72 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 72 0 13 (0,13) 1
  · change directData.mixedMaps[72]!.pairNumbers[0]! = 13
    rw [mixed_numbers_code072]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (0,13) 0 0 8 4 72
      masks000 masks013 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[72]!.signs[0]! = 1
    rw [mixed_signs_code072]
    decide
  · exact Or.inl rfl

theorem mixed_row_code072_index001 :
    MixedNaturalRow directData (72 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 72 1 79 (1,12) 1
  · change directData.mixedMaps[72]!.pairNumbers[1]! = 79
    rw [mixed_numbers_code072]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (1,12) 8 0 0 4 72
      masks001 masks012 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[72]!.signs[1]! = 1
    rw [mixed_signs_code072]
    decide
  · exact Or.inl rfl

theorem mixed_row_code072_index002 :
    MixedNaturalRow directData (72 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 72 2 1161 (17,22) 1
  · change directData.mixedMaps[72]!.pairNumbers[2]! = 1161
    rw [mixed_numbers_code072]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (17,22) 10 0 2 4 72
      masks017 masks022 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[72]!.signs[2]! = 1
    rw [mixed_signs_code072]
    decide
  · exact Or.inl rfl

theorem mixed_row_code072_index003 :
    MixedNaturalRow directData (72 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 72 3 1637 (24,29) 1
  · change directData.mixedMaps[72]!.pairNumbers[3]! = 1637
    rw [mixed_numbers_code072]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (24,29) 10 2 2 6 72
      masks024 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[72]!.signs[3]! = 1
    rw [mixed_signs_code072]
    decide
  · exact Or.inl rfl

theorem mixed_row_code072_index004 :
    MixedNaturalRow directData (72 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 72 4 2113 (31,36) 1
  · change directData.mixedMaps[72]!.pairNumbers[4]! = 2113
    rw [mixed_numbers_code072]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (31,36) 8 2 0 6 72
      masks031 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[72]!.signs[4]! = 1
    rw [mixed_signs_code072]
    decide
  · exact Or.inl rfl

theorem mixed_row_code072_index005 :
    MixedNaturalRow directData (72 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 72 5 2589 (38,43) 1
  · change directData.mixedMaps[72]!.pairNumbers[5]! = 2589
    rw [mixed_numbers_code072]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (38,43) 9 0 1 4 72
      masks038 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[72]!.signs[5]! = 1
    rw [mixed_signs_code072]
    decide
  · exact Or.inl rfl

theorem mixed_row_code072_index006 :
    MixedNaturalRow directData (72 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 72 6 3269 (48,53) 1
  · change directData.mixedMaps[72]!.pairNumbers[6]! = 3269
    rw [mixed_numbers_code072]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (48,53) 9 1 1 5 72
      masks048 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[72]!.signs[6]! = 1
    rw [mixed_signs_code072]
    decide
  · exact Or.inl rfl

theorem mixed_row_code072_index007 :
    MixedNaturalRow directData (72 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 72 7 3949 (58,63) 1
  · change directData.mixedMaps[72]!.pairNumbers[7]! = 3949
    rw [mixed_numbers_code072]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (58,63) 8 1 0 5 72
      masks058 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[72]!.signs[7]! = 1
    rw [mixed_signs_code072]
    decide
  · exact Or.inl rfl

theorem mixed_row_code072_index008 :
    MixedNaturalRow directData (72 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 72 8 149 (2,15) 1
  · change directData.mixedMaps[72]!.pairNumbers[8]! = 149
    rw [mixed_numbers_code072]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (2,15) 8 8 0 12 72
      masks002 masks015 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[72]!.signs[8]! = 1
    rw [mixed_signs_code072]
    decide
  · exact Or.inl rfl

theorem mixed_row_code072_index009 :
    MixedNaturalRow directData (72 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 72 9 215 (3,14) 1
  · change directData.mixedMaps[72]!.pairNumbers[9]! = 215
    rw [mixed_numbers_code072]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (3,14) 0 8 8 12 72
      masks003 masks014 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[72]!.signs[9]! = 1
    rw [mixed_signs_code072]
    decide
  · exact Or.inl rfl

theorem mixed_row_code072_index010 :
    MixedNaturalRow directData (72 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 72 10 805 (12,1) 1
  · change directData.mixedMaps[72]!.pairNumbers[10]! = 805
    rw [mixed_numbers_code072]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (12,1) 0 4 8 0 72
      masks012 masks001 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[72]!.signs[10]! = 1
    rw [mixed_signs_code072]
    decide
  · exact Or.inl rfl

theorem mixed_row_code072_index011 :
    MixedNaturalRow directData (72 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 72 11 1491 (22,17) 1
  · change directData.mixedMaps[72]!.pairNumbers[11]! = 1491
    rw [mixed_numbers_code072]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (22,17) 2 4 10 0 72
      masks022 masks017 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[72]!.signs[11]! = 1
    rw [mixed_signs_code072]
    decide
  · exact Or.inl rfl

theorem mixed_row_code072_index012 :
    MixedNaturalRow directData (72 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 72 12 1967 (29,24) 1
  · change directData.mixedMaps[72]!.pairNumbers[12]! = 1967
    rw [mixed_numbers_code072]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (29,24) 2 6 10 2 72
      masks029 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[72]!.signs[12]! = 1
    rw [mixed_signs_code072]
    decide
  · exact Or.inl rfl

theorem mixed_row_code072_index013 :
    MixedNaturalRow directData (72 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 72 13 2443 (36,31) 1
  · change directData.mixedMaps[72]!.pairNumbers[13]! = 2443
    rw [mixed_numbers_code072]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (36,31) 0 6 8 2 72
      masks036 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[72]!.signs[13]! = 1
    rw [mixed_signs_code072]
    decide
  · exact Or.inl rfl

theorem mixed_row_code072_index014 :
    MixedNaturalRow directData (72 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 72 14 2919 (43,38) 1
  · change directData.mixedMaps[72]!.pairNumbers[14]! = 2919
    rw [mixed_numbers_code072]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (43,38) 1 4 9 0 72
      masks043 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[72]!.signs[14]! = 1
    rw [mixed_signs_code072]
    decide
  · exact Or.inl rfl

theorem mixed_row_code072_index015 :
    MixedNaturalRow directData (72 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 72 15 3599 (53,48) 1
  · change directData.mixedMaps[72]!.pairNumbers[15]! = 3599
    rw [mixed_numbers_code072]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (53,48) 1 5 9 1 72
      masks053 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[72]!.signs[15]! = 1
    rw [mixed_signs_code072]
    decide
  · exact Or.inl rfl

theorem mixed_row_code072_index016 :
    MixedNaturalRow directData (72 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 72 16 4279 (63,58) 1
  · change directData.mixedMaps[72]!.pairNumbers[16]! = 4279
    rw [mixed_numbers_code072]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (63,58) 0 5 8 1 72
      masks063 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[72]!.signs[16]! = 1
    rw [mixed_signs_code072]
    decide
  · exact Or.inl rfl

theorem mixed_row_code072_index017 :
    MixedNaturalRow directData (72 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 72 17 871 (13,0) 1
  · change directData.mixedMaps[72]!.pairNumbers[17]! = 871
    rw [mixed_numbers_code072]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (13,0) 8 4 0 0 72
      masks013 masks000 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[72]!.signs[17]! = 1
    rw [mixed_signs_code072]
    decide
  · exact Or.inl rfl

theorem mixed_row_code072_index018 :
    MixedNaturalRow directData (72 : Fin 256) 18 := by
  apply mixed_natural_row_of_queries directData 72 18 941 (14,3) 1
  · change directData.mixedMaps[72]!.pairNumbers[18]! = 941
    rw [mixed_numbers_code072]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (14,3) 8 12 0 8 72
      masks014 masks003 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[72]!.signs[18]! = 1
    rw [mixed_signs_code072]
    decide
  · exact Or.inl rfl

theorem mixed_row_code072_index019 :
    MixedNaturalRow directData (72 : Fin 256) 19 := by
  apply mixed_natural_row_of_queries directData 72 19 1007 (15,2) 1
  · change directData.mixedMaps[72]!.pairNumbers[19]! = 1007
    rw [mixed_numbers_code072]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (15,2) 0 12 8 8 72
      masks015 masks002 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[72]!.signs[19]! = 1
    rw [mixed_signs_code072]
    decide
  · exact Or.inl rfl

theorem mixed_row_code072_index020 :
    MixedNaturalRow directData (72 : Fin 256) 20 := by
  apply mixed_natural_row_of_queries directData 72 20 541 (8,5) (-1)
  · change directData.mixedMaps[72]!.pairNumbers[20]! = 541
    rw [mixed_numbers_code072]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (8,5) 4 4 12 0 72
      masks008 masks005 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[72]!.signs[20]! = (-1)
    rw [mixed_signs_code072]
    decide
  · exact Or.inr rfl

theorem mixed_row_code072_index021 :
    MixedNaturalRow directData (72 : Fin 256) 21 := by
  apply mixed_natural_row_of_queries directData 72 21 607 (9,4) (-1)
  · change directData.mixedMaps[72]!.pairNumbers[21]! = 607
    rw [mixed_numbers_code072]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (9,4) 12 4 4 0 72
      masks009 masks004 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[72]!.signs[21]! = (-1)
    rw [mixed_signs_code072]
    decide
  · exact Or.inr rfl

theorem mixed_row_code072_index022 :
    MixedNaturalRow directData (72 : Fin 256) 22 := by
  apply mixed_natural_row_of_queries directData 72 22 677 (10,7) (-1)
  · change directData.mixedMaps[72]!.pairNumbers[22]! = 677
    rw [mixed_numbers_code072]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (10,7) 12 12 4 8 72
      masks010 masks007 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[72]!.signs[22]! = (-1)
    rw [mixed_signs_code072]
    decide
  · exact Or.inr rfl

theorem mixed_row_code072_index023 :
    MixedNaturalRow directData (72 : Fin 256) 23 := by
  apply mixed_natural_row_of_queries directData 72 23 743 (11,6) (-1)
  · change directData.mixedMaps[72]!.pairNumbers[23]! = 743
    rw [mixed_numbers_code072]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (11,6) 4 12 12 8 72
      masks011 masks006 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[72]!.signs[23]! = (-1)
    rw [mixed_signs_code072]
    decide
  · exact Or.inr rfl

theorem mixed_row_code072_index024 :
    MixedNaturalRow directData (72 : Fin 256) 24 := by
  apply mixed_natural_row_of_queries directData 72 24 277 (4,9) (-1)
  · change directData.mixedMaps[72]!.pairNumbers[24]! = 277
    rw [mixed_numbers_code072]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (4,9) 4 0 12 4 72
      masks004 masks009 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[72]!.signs[24]! = (-1)
    rw [mixed_signs_code072]
    decide
  · exact Or.inr rfl

theorem mixed_row_code072_index025 :
    MixedNaturalRow directData (72 : Fin 256) 25 := by
  apply mixed_natural_row_of_queries directData 72 25 343 (5,8) (-1)
  · change directData.mixedMaps[72]!.pairNumbers[25]! = 343
    rw [mixed_numbers_code072]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (5,8) 12 0 4 4 72
      masks005 masks008 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[72]!.signs[25]! = (-1)
    rw [mixed_signs_code072]
    decide
  · exact Or.inr rfl

theorem mixed_row_code072_index026 :
    MixedNaturalRow directData (72 : Fin 256) 26 := by
  apply mixed_natural_row_of_queries directData 72 26 413 (6,11) (-1)
  · change directData.mixedMaps[72]!.pairNumbers[26]! = 413
    rw [mixed_numbers_code072]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (6,11) 12 8 4 12 72
      masks006 masks011 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[72]!.signs[26]! = (-1)
    rw [mixed_signs_code072]
    decide
  · exact Or.inr rfl

theorem mixed_row_code072_index027 :
    MixedNaturalRow directData (72 : Fin 256) 27 := by
  apply mixed_natural_row_of_queries directData 72 27 479 (7,10) (-1)
  · change directData.mixedMaps[72]!.pairNumbers[27]! = 479
    rw [mixed_numbers_code072]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (7,10) 4 8 12 12 72
      masks007 masks010 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[72]!.signs[27]! = (-1)
    rw [mixed_signs_code072]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code072 :
    ∀ i : Fin ((mixedCoordinates directData).gram 72).dimension,
      MixedRowSound directData (72 : Fin 256) i := by
  apply mixed_rows_of_natural directData 72 28 mixed_dimension_code072
  intro j
  fin_cases j
  · exact mixed_row_code072_index000
  · exact mixed_row_code072_index001
  · exact mixed_row_code072_index002
  · exact mixed_row_code072_index003
  · exact mixed_row_code072_index004
  · exact mixed_row_code072_index005
  · exact mixed_row_code072_index006
  · exact mixed_row_code072_index007
  · exact mixed_row_code072_index008
  · exact mixed_row_code072_index009
  · exact mixed_row_code072_index010
  · exact mixed_row_code072_index011
  · exact mixed_row_code072_index012
  · exact mixed_row_code072_index013
  · exact mixed_row_code072_index014
  · exact mixed_row_code072_index015
  · exact mixed_row_code072_index016
  · exact mixed_row_code072_index017
  · exact mixed_row_code072_index018
  · exact mixed_row_code072_index019
  · exact mixed_row_code072_index020
  · exact mixed_row_code072_index021
  · exact mixed_row_code072_index022
  · exact mixed_row_code072_index023
  · exact mixed_row_code072_index024
  · exact mixed_row_code072_index025
  · exact mixed_row_code072_index026
  · exact mixed_row_code072_index027

end PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data
