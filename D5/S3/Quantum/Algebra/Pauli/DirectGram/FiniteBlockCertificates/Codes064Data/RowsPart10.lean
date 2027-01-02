/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/RowsPart10
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/RowsPart10.holo_row_code076_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes064Data.FactsPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code076_index000 :
    HoloNaturalRow directData (76 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 76 0 9 (sortPair 0 9) 1
  · change directData.holoMaps[76]!.pairNumbers[0]! = 9
    rw [holo_numbers_code076]
    decide
  · exact row_decode_of_list_query directData 9 (sortPair 0 9) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 9) 0 0 12 4 76
      masks000 masks009 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[76]!.signs[0]! = 1
    rw [holo_signs_code076]
    decide
  · exact Or.inl rfl

theorem holo_row_code076_index001 :
    HoloNaturalRow directData (76 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 76 1 74 (sortPair 1 8) 1
  · change directData.holoMaps[76]!.pairNumbers[1]! = 74
    rw [holo_numbers_code076]
    decide
  · exact row_decode_of_list_query directData 74 (sortPair 1 8) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 8) 8 0 4 4 76
      masks001 masks008 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[76]!.signs[1]! = 1
    rw [holo_signs_code076]
    decide
  · exact Or.inl rfl

theorem holo_row_code076_index002 :
    HoloNaturalRow directData (76 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 76 2 1007 (sortPair 17 21) 1
  · change directData.holoMaps[76]!.pairNumbers[2]! = 1007
    rw [holo_numbers_code076]
    decide
  · exact row_decode_of_list_query directData 1007 (sortPair 17 21) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 17 21) 10 0 6 4 76
      masks017 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[76]!.signs[2]! = 1
    rw [holo_signs_code076]
    decide
  · exact Or.inl rfl

theorem holo_row_code076_index003 :
    HoloNaturalRow directData (76 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 76 3 1336 (sortPair 24 28) 1
  · change directData.holoMaps[76]!.pairNumbers[3]! = 1336
    rw [holo_numbers_code076]
    decide
  · exact row_decode_of_list_query directData 1336 (sortPair 24 28) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 24 28) 10 2 6 6 76
      masks024 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[76]!.signs[3]! = 1
    rw [holo_signs_code076]
    decide
  · exact Or.inl rfl

theorem holo_row_code076_index004 :
    HoloNaturalRow directData (76 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 76 4 1616 (sortPair 31 35) 1
  · change directData.holoMaps[76]!.pairNumbers[4]! = 1616
    rw [holo_numbers_code076]
    decide
  · exact row_decode_of_list_query directData 1616 (sortPair 31 35) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 31 35) 8 2 4 6 76
      masks031 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[76]!.signs[4]! = 1
    rw [holo_signs_code076]
    decide
  · exact Or.inl rfl

theorem holo_row_code076_index005 :
    HoloNaturalRow directData (76 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 76 5 1847 (sortPair 38 42) 1
  · change directData.holoMaps[76]!.pairNumbers[5]! = 1847
    rw [holo_numbers_code076]
    decide
  · exact row_decode_of_list_query directData 1847 (sortPair 38 42) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 38 42) 9 0 5 4 76
      masks038 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[76]!.signs[5]! = 1
    rw [holo_signs_code076]
    decide
  · exact Or.inl rfl

theorem holo_row_code076_index006 :
    HoloNaturalRow directData (76 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 76 6 2092 (sortPair 48 52) 1
  · change directData.holoMaps[76]!.pairNumbers[6]! = 2092
    rw [holo_numbers_code076]
    decide
  · exact row_decode_of_list_query directData 2092 (sortPair 48 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 48 52) 9 1 5 5 76
      masks048 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[76]!.signs[6]! = 1
    rw [holo_signs_code076]
    decide
  · exact Or.inl rfl

theorem holo_row_code076_index007 :
    HoloNaturalRow directData (76 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 76 7 2237 (sortPair 58 62) 1
  · change directData.holoMaps[76]!.pairNumbers[7]! = 2237
    rw [holo_numbers_code076]
    decide
  · exact row_decode_of_list_query directData 2237 (sortPair 58 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 58 62) 8 1 4 5 76
      masks058 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[76]!.signs[7]! = 1
    rw [holo_signs_code076]
    decide
  · exact Or.inl rfl

theorem holo_row_code076_index008 :
    HoloNaturalRow directData (76 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 76 8 142 (sortPair 2 11) 1
  · change directData.holoMaps[76]!.pairNumbers[8]! = 142
    rw [holo_numbers_code076]
    decide
  · exact row_decode_of_list_query directData 142 (sortPair 2 11) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 11) 8 8 4 12 76
      masks002 masks011 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[76]!.signs[8]! = 1
    rw [holo_signs_code076]
    decide
  · exact Or.inl rfl

theorem holo_row_code076_index009 :
    HoloNaturalRow directData (76 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 76 9 205 (sortPair 3 10) 1
  · change directData.holoMaps[76]!.pairNumbers[9]! = 205
    rw [holo_numbers_code076]
    decide
  · exact row_decode_of_list_query directData 205 (sortPair 3 10) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 10) 0 8 12 12 76
      masks003 masks010 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[76]!.signs[9]! = 1
    rw [holo_signs_code076]
    decide
  · exact Or.inl rfl

theorem holo_row_code076_index010 :
    HoloNaturalRow directData (76 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 76 10 271 (sortPair 4 13) (-1)
  · change directData.holoMaps[76]!.pairNumbers[10]! = 271
    rw [holo_numbers_code076]
    decide
  · exact row_decode_of_list_query directData 271 (sortPair 4 13) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 13) 4 0 8 4 76
      masks004 masks013 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[76]!.signs[10]! = (-1)
    rw [holo_signs_code076]
    decide
  · exact Or.inr rfl

theorem holo_row_code076_index011 :
    HoloNaturalRow directData (76 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 76 11 332 (sortPair 5 12) (-1)
  · change directData.holoMaps[76]!.pairNumbers[11]! = 332
    rw [holo_numbers_code076]
    decide
  · exact row_decode_of_list_query directData 332 (sortPair 5 12) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 12) 12 0 0 4 76
      masks005 masks012 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[76]!.signs[11]! = (-1)
    rw [holo_signs_code076]
    decide
  · exact Or.inr rfl

theorem holo_row_code076_index012 :
    HoloNaturalRow directData (76 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 76 12 396 (sortPair 6 15) (-1)
  · change directData.holoMaps[76]!.pairNumbers[12]! = 396
    rw [holo_numbers_code076]
    decide
  · exact row_decode_of_list_query directData 396 (sortPair 6 15) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 15) 12 8 0 12 76
      masks006 masks015 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[76]!.signs[12]! = (-1)
    rw [holo_signs_code076]
    decide
  · exact Or.inr rfl

theorem holo_row_code076_index013 :
    HoloNaturalRow directData (76 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 76 13 455 (sortPair 7 14) (-1)
  · change directData.holoMaps[76]!.pairNumbers[13]! = 455
    rw [holo_numbers_code076]
    decide
  · exact row_decode_of_list_query directData 455 (sortPair 7 14) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 14) 4 8 8 12 76
      masks007 masks014 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[76]!.signs[13]! = (-1)
    rw [holo_signs_code076]
    decide
  · exact Or.inr rfl

theorem holo_rows_code076 :
    ∀ i : Fin ((holoCoordinates directData).gram 76).dimension,
      HoloRowSound directData (76 : Fin 256) i := by
  apply holo_rows_of_natural directData 76 14 holo_dimension_code076
  intro j
  fin_cases j
  · exact holo_row_code076_index000
  · exact holo_row_code076_index001
  · exact holo_row_code076_index002
  · exact holo_row_code076_index003
  · exact holo_row_code076_index004
  · exact holo_row_code076_index005
  · exact holo_row_code076_index006
  · exact holo_row_code076_index007
  · exact holo_row_code076_index008
  · exact holo_row_code076_index009
  · exact holo_row_code076_index010
  · exact holo_row_code076_index011
  · exact holo_row_code076_index012
  · exact holo_row_code076_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code076_index000 :
    MixedNaturalRow directData (76 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 76 0 9 (0,9) 1
  · change directData.mixedMaps[76]!.pairNumbers[0]! = 9
    rw [mixed_numbers_code076]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (0,9) 0 0 12 4 76
      masks000 masks009 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[76]!.signs[0]! = 1
    rw [mixed_signs_code076]
    decide
  · exact Or.inl rfl

theorem mixed_row_code076_index001 :
    MixedNaturalRow directData (76 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 76 1 75 (1,8) 1
  · change directData.mixedMaps[76]!.pairNumbers[1]! = 75
    rw [mixed_numbers_code076]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (1,8) 8 0 4 4 76
      masks001 masks008 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[76]!.signs[1]! = 1
    rw [mixed_signs_code076]
    decide
  · exact Or.inl rfl

theorem mixed_row_code076_index002 :
    MixedNaturalRow directData (76 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 76 2 1160 (17,21) 1
  · change directData.mixedMaps[76]!.pairNumbers[2]! = 1160
    rw [mixed_numbers_code076]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (17,21) 10 0 6 4 76
      masks017 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[76]!.signs[2]! = 1
    rw [mixed_signs_code076]
    decide
  · exact Or.inl rfl

theorem mixed_row_code076_index003 :
    MixedNaturalRow directData (76 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 76 3 1636 (24,28) 1
  · change directData.mixedMaps[76]!.pairNumbers[3]! = 1636
    rw [mixed_numbers_code076]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (24,28) 10 2 6 6 76
      masks024 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[76]!.signs[3]! = 1
    rw [mixed_signs_code076]
    decide
  · exact Or.inl rfl

theorem mixed_row_code076_index004 :
    MixedNaturalRow directData (76 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 76 4 2112 (31,35) 1
  · change directData.mixedMaps[76]!.pairNumbers[4]! = 2112
    rw [mixed_numbers_code076]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (31,35) 8 2 4 6 76
      masks031 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[76]!.signs[4]! = 1
    rw [mixed_signs_code076]
    decide
  · exact Or.inl rfl

theorem mixed_row_code076_index005 :
    MixedNaturalRow directData (76 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 76 5 2588 (38,42) 1
  · change directData.mixedMaps[76]!.pairNumbers[5]! = 2588
    rw [mixed_numbers_code076]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (38,42) 9 0 5 4 76
      masks038 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[76]!.signs[5]! = 1
    rw [mixed_signs_code076]
    decide
  · exact Or.inl rfl

theorem mixed_row_code076_index006 :
    MixedNaturalRow directData (76 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 76 6 3268 (48,52) 1
  · change directData.mixedMaps[76]!.pairNumbers[6]! = 3268
    rw [mixed_numbers_code076]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (48,52) 9 1 5 5 76
      masks048 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[76]!.signs[6]! = 1
    rw [mixed_signs_code076]
    decide
  · exact Or.inl rfl

theorem mixed_row_code076_index007 :
    MixedNaturalRow directData (76 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 76 7 3948 (58,62) 1
  · change directData.mixedMaps[76]!.pairNumbers[7]! = 3948
    rw [mixed_numbers_code076]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (58,62) 8 1 4 5 76
      masks058 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[76]!.signs[7]! = 1
    rw [mixed_signs_code076]
    decide
  · exact Or.inl rfl

theorem mixed_row_code076_index008 :
    MixedNaturalRow directData (76 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 76 8 145 (2,11) 1
  · change directData.mixedMaps[76]!.pairNumbers[8]! = 145
    rw [mixed_numbers_code076]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (2,11) 8 8 4 12 76
      masks002 masks011 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[76]!.signs[8]! = 1
    rw [mixed_signs_code076]
    decide
  · exact Or.inl rfl

theorem mixed_row_code076_index009 :
    MixedNaturalRow directData (76 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 76 9 211 (3,10) 1
  · change directData.mixedMaps[76]!.pairNumbers[9]! = 211
    rw [mixed_numbers_code076]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (3,10) 0 8 12 12 76
      masks003 masks010 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[76]!.signs[9]! = 1
    rw [mixed_signs_code076]
    decide
  · exact Or.inl rfl

theorem mixed_row_code076_index010 :
    MixedNaturalRow directData (76 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 76 10 537 (8,1) 1
  · change directData.mixedMaps[76]!.pairNumbers[10]! = 537
    rw [mixed_numbers_code076]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (8,1) 4 4 8 0 76
      masks008 masks001 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[76]!.signs[10]! = 1
    rw [mixed_signs_code076]
    decide
  · exact Or.inl rfl

theorem mixed_row_code076_index011 :
    MixedNaturalRow directData (76 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 76 11 1424 (21,17) 1
  · change directData.mixedMaps[76]!.pairNumbers[11]! = 1424
    rw [mixed_numbers_code076]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (21,17) 6 4 10 0 76
      masks021 masks017 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[76]!.signs[11]! = 1
    rw [mixed_signs_code076]
    decide
  · exact Or.inl rfl

theorem mixed_row_code076_index012 :
    MixedNaturalRow directData (76 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 76 12 1900 (28,24) 1
  · change directData.mixedMaps[76]!.pairNumbers[12]! = 1900
    rw [mixed_numbers_code076]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (28,24) 6 6 10 2 76
      masks028 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[76]!.signs[12]! = 1
    rw [mixed_signs_code076]
    decide
  · exact Or.inl rfl

theorem mixed_row_code076_index013 :
    MixedNaturalRow directData (76 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 76 13 2376 (35,31) 1
  · change directData.mixedMaps[76]!.pairNumbers[13]! = 2376
    rw [mixed_numbers_code076]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (35,31) 4 6 8 2 76
      masks035 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[76]!.signs[13]! = 1
    rw [mixed_signs_code076]
    decide
  · exact Or.inl rfl

theorem mixed_row_code076_index014 :
    MixedNaturalRow directData (76 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 76 14 2852 (42,38) 1
  · change directData.mixedMaps[76]!.pairNumbers[14]! = 2852
    rw [mixed_numbers_code076]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (42,38) 5 4 9 0 76
      masks042 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[76]!.signs[14]! = 1
    rw [mixed_signs_code076]
    decide
  · exact Or.inl rfl

theorem mixed_row_code076_index015 :
    MixedNaturalRow directData (76 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 76 15 3532 (52,48) 1
  · change directData.mixedMaps[76]!.pairNumbers[15]! = 3532
    rw [mixed_numbers_code076]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (52,48) 5 5 9 1 76
      masks052 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[76]!.signs[15]! = 1
    rw [mixed_signs_code076]
    decide
  · exact Or.inl rfl

theorem mixed_row_code076_index016 :
    MixedNaturalRow directData (76 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 76 16 4212 (62,58) 1
  · change directData.mixedMaps[76]!.pairNumbers[16]! = 4212
    rw [mixed_numbers_code076]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (62,58) 4 5 8 1 76
      masks062 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[76]!.signs[16]! = 1
    rw [mixed_signs_code076]
    decide
  · exact Or.inl rfl

theorem mixed_row_code076_index017 :
    MixedNaturalRow directData (76 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 76 17 603 (9,0) 1
  · change directData.mixedMaps[76]!.pairNumbers[17]! = 603
    rw [mixed_numbers_code076]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (9,0) 12 4 0 0 76
      masks009 masks000 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[76]!.signs[17]! = 1
    rw [mixed_signs_code076]
    decide
  · exact Or.inl rfl

theorem mixed_row_code076_index018 :
    MixedNaturalRow directData (76 : Fin 256) 18 := by
  apply mixed_natural_row_of_queries directData 76 18 673 (10,3) 1
  · change directData.mixedMaps[76]!.pairNumbers[18]! = 673
    rw [mixed_numbers_code076]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (10,3) 12 12 0 8 76
      masks010 masks003 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[76]!.signs[18]! = 1
    rw [mixed_signs_code076]
    decide
  · exact Or.inl rfl

theorem mixed_row_code076_index019 :
    MixedNaturalRow directData (76 : Fin 256) 19 := by
  apply mixed_natural_row_of_queries directData 76 19 739 (11,2) 1
  · change directData.mixedMaps[76]!.pairNumbers[19]! = 739
    rw [mixed_numbers_code076]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (11,2) 4 12 8 8 76
      masks011 masks002 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[76]!.signs[19]! = 1
    rw [mixed_signs_code076]
    decide
  · exact Or.inl rfl

theorem mixed_row_code076_index020 :
    MixedNaturalRow directData (76 : Fin 256) 20 := by
  apply mixed_natural_row_of_queries directData 76 20 281 (4,13) (-1)
  · change directData.mixedMaps[76]!.pairNumbers[20]! = 281
    rw [mixed_numbers_code076]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (4,13) 4 0 8 4 76
      masks004 masks013 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[76]!.signs[20]! = (-1)
    rw [mixed_signs_code076]
    decide
  · exact Or.inr rfl

theorem mixed_row_code076_index021 :
    MixedNaturalRow directData (76 : Fin 256) 21 := by
  apply mixed_natural_row_of_queries directData 76 21 347 (5,12) (-1)
  · change directData.mixedMaps[76]!.pairNumbers[21]! = 347
    rw [mixed_numbers_code076]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (5,12) 12 0 0 4 76
      masks005 masks012 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[76]!.signs[21]! = (-1)
    rw [mixed_signs_code076]
    decide
  · exact Or.inr rfl

theorem mixed_row_code076_index022 :
    MixedNaturalRow directData (76 : Fin 256) 22 := by
  apply mixed_natural_row_of_queries directData 76 22 417 (6,15) (-1)
  · change directData.mixedMaps[76]!.pairNumbers[22]! = 417
    rw [mixed_numbers_code076]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (6,15) 12 8 0 12 76
      masks006 masks015 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[76]!.signs[22]! = (-1)
    rw [mixed_signs_code076]
    decide
  · exact Or.inr rfl

theorem mixed_row_code076_index023 :
    MixedNaturalRow directData (76 : Fin 256) 23 := by
  apply mixed_natural_row_of_queries directData 76 23 483 (7,14) (-1)
  · change directData.mixedMaps[76]!.pairNumbers[23]! = 483
    rw [mixed_numbers_code076]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (7,14) 4 8 8 12 76
      masks007 masks014 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[76]!.signs[23]! = (-1)
    rw [mixed_signs_code076]
    decide
  · exact Or.inr rfl

theorem mixed_row_code076_index024 :
    MixedNaturalRow directData (76 : Fin 256) 24 := by
  apply mixed_natural_row_of_queries directData 76 24 809 (12,5) (-1)
  · change directData.mixedMaps[76]!.pairNumbers[24]! = 809
    rw [mixed_numbers_code076]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (12,5) 0 4 12 0 76
      masks012 masks005 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[76]!.signs[24]! = (-1)
    rw [mixed_signs_code076]
    decide
  · exact Or.inr rfl

theorem mixed_row_code076_index025 :
    MixedNaturalRow directData (76 : Fin 256) 25 := by
  apply mixed_natural_row_of_queries directData 76 25 875 (13,4) (-1)
  · change directData.mixedMaps[76]!.pairNumbers[25]! = 875
    rw [mixed_numbers_code076]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (13,4) 8 4 4 0 76
      masks013 masks004 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[76]!.signs[25]! = (-1)
    rw [mixed_signs_code076]
    decide
  · exact Or.inr rfl

theorem mixed_row_code076_index026 :
    MixedNaturalRow directData (76 : Fin 256) 26 := by
  apply mixed_natural_row_of_queries directData 76 26 945 (14,7) (-1)
  · change directData.mixedMaps[76]!.pairNumbers[26]! = 945
    rw [mixed_numbers_code076]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (14,7) 8 12 4 8 76
      masks014 masks007 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[76]!.signs[26]! = (-1)
    rw [mixed_signs_code076]
    decide
  · exact Or.inr rfl

theorem mixed_row_code076_index027 :
    MixedNaturalRow directData (76 : Fin 256) 27 := by
  apply mixed_natural_row_of_queries directData 76 27 1011 (15,6) (-1)
  · change directData.mixedMaps[76]!.pairNumbers[27]! = 1011
    rw [mixed_numbers_code076]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (15,6) 0 12 12 8 76
      masks015 masks006 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[76]!.signs[27]! = (-1)
    rw [mixed_signs_code076]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code076 :
    ∀ i : Fin ((mixedCoordinates directData).gram 76).dimension,
      MixedRowSound directData (76 : Fin 256) i := by
  apply mixed_rows_of_natural directData 76 28 mixed_dimension_code076
  intro j
  fin_cases j
  · exact mixed_row_code076_index000
  · exact mixed_row_code076_index001
  · exact mixed_row_code076_index002
  · exact mixed_row_code076_index003
  · exact mixed_row_code076_index004
  · exact mixed_row_code076_index005
  · exact mixed_row_code076_index006
  · exact mixed_row_code076_index007
  · exact mixed_row_code076_index008
  · exact mixed_row_code076_index009
  · exact mixed_row_code076_index010
  · exact mixed_row_code076_index011
  · exact mixed_row_code076_index012
  · exact mixed_row_code076_index013
  · exact mixed_row_code076_index014
  · exact mixed_row_code076_index015
  · exact mixed_row_code076_index016
  · exact mixed_row_code076_index017
  · exact mixed_row_code076_index018
  · exact mixed_row_code076_index019
  · exact mixed_row_code076_index020
  · exact mixed_row_code076_index021
  · exact mixed_row_code076_index022
  · exact mixed_row_code076_index023
  · exact mixed_row_code076_index024
  · exact mixed_row_code076_index025
  · exact mixed_row_code076_index026
  · exact mixed_row_code076_index027

end PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data
