/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/RowsPart00
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/RowsPart00.holo_row_code096_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes096Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code096_index000 :
    HoloNaturalRow directData (96 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 96 0 36 (sortPair 0 36) 1
  · change directData.holoMaps[96]!.pairNumbers[0]! = 36
    rw [holo_numbers_code096]
    decide
  · exact row_decode_of_list_query directData 36 (sortPair 0 36) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 36) 0 0 0 6 96
      masks000 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[96]!.signs[0]! = 1
    rw [holo_signs_code096]
    decide
  · exact Or.inl rfl

theorem holo_row_code096_index001 :
    HoloNaturalRow directData (96 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 96 1 756 (sortPair 12 30) 1
  · change directData.holoMaps[96]!.pairNumbers[1]! = 756
    rw [holo_numbers_code096]
    decide
  · exact row_decode_of_list_query directData 756 (sortPair 12 30) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 12 30) 0 4 0 2 96
      masks012 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[96]!.signs[1]! = 1
    rw [holo_signs_code096]
    decide
  · exact Or.inl rfl

theorem holo_row_code096_index002 :
    HoloNaturalRow directData (96 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 96 2 811 (sortPair 13 31) 1
  · change directData.holoMaps[96]!.pairNumbers[2]! = 811
    rw [holo_numbers_code096]
    decide
  · exact row_decode_of_list_query directData 811 (sortPair 13 31) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 13 31) 8 4 8 2 96
      masks013 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[96]!.signs[2]! = 1
    rw [holo_signs_code096]
    decide
  · exact Or.inl rfl

theorem holo_row_code096_index003 :
    HoloNaturalRow directData (96 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 96 3 865 (sortPair 14 32) 1
  · change directData.holoMaps[96]!.pairNumbers[3]! = 865
    rw [holo_numbers_code096]
    decide
  · exact row_decode_of_list_query directData 865 (sortPair 14 32) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 32) 8 12 8 10 96
      masks014 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[96]!.signs[3]! = 1
    rw [holo_signs_code096]
    decide
  · exact Or.inl rfl

theorem holo_row_code096_index004 :
    HoloNaturalRow directData (96 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 96 4 918 (sortPair 15 33) 1
  · change directData.holoMaps[96]!.pairNumbers[4]! = 918
    rw [holo_numbers_code096]
    decide
  · exact row_decode_of_list_query directData 918 (sortPair 15 33) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 33) 0 12 0 10 96
      masks015 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[96]!.signs[4]! = 1
    rw [holo_signs_code096]
    decide
  · exact Or.inl rfl

theorem holo_row_code096_index005 :
    HoloNaturalRow directData (96 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 96 5 1981 (sortPair 43 46) 1
  · change directData.holoMaps[96]!.pairNumbers[5]! = 1981
    rw [holo_numbers_code096]
    decide
  · exact row_decode_of_list_query directData 1981 (sortPair 43 46) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 43 46) 1 4 1 2 96
      masks043 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[96]!.signs[5]! = 1
    rw [holo_signs_code096]
    decide
  · exact Or.inl rfl

theorem holo_row_code096_index006 :
    HoloNaturalRow directData (96 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 96 6 2176 (sortPair 53 56) 1
  · change directData.holoMaps[96]!.pairNumbers[6]! = 2176
    rw [holo_numbers_code096]
    decide
  · exact row_decode_of_list_query directData 2176 (sortPair 53 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 53 56) 1 5 1 3 96
      masks053 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[96]!.signs[6]! = 1
    rw [holo_signs_code096]
    decide
  · exact Or.inl rfl

theorem holo_row_code096_index007 :
    HoloNaturalRow directData (96 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 96 7 2271 (sortPair 63 66) 1
  · change directData.holoMaps[96]!.pairNumbers[7]! = 2271
    rw [holo_numbers_code096]
    decide
  · exact row_decode_of_list_query directData 2271 (sortPair 63 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 63 66) 0 5 0 3 96
      masks063 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[96]!.signs[7]! = 1
    rw [holo_signs_code096]
    decide
  · exact Or.inl rfl

theorem holo_row_code096_index008 :
    HoloNaturalRow directData (96 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 96 8 534 (sortPair 8 34) (-1)
  · change directData.holoMaps[96]!.pairNumbers[8]! = 534
    rw [holo_numbers_code096]
    decide
  · exact row_decode_of_list_query directData 534 (sortPair 8 34) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 8 34) 4 4 4 2 96
      masks008 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[96]!.signs[8]! = (-1)
    rw [holo_signs_code096]
    decide
  · exact Or.inr rfl

theorem holo_row_code096_index009 :
    HoloNaturalRow directData (96 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 96 9 293 (sortPair 4 35) (-1)
  · change directData.holoMaps[96]!.pairNumbers[9]! = 293
    rw [holo_numbers_code096]
    decide
  · exact row_decode_of_list_query directData 293 (sortPair 4 35) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 35) 4 0 4 6 96
      masks004 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[96]!.signs[9]! = (-1)
    rw [holo_signs_code096]
    decide
  · exact Or.inr rfl

theorem holo_row_code096_index010 :
    HoloNaturalRow directData (96 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 96 10 1244 (sortPair 22 23) (-1)
  · change directData.holoMaps[96]!.pairNumbers[10]! = 1244
    rw [holo_numbers_code096]
    decide
  · exact row_decode_of_list_query directData 1244 (sortPair 22 23) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 22 23) 2 4 2 2 96
      masks022 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[96]!.signs[10]! = (-1)
    rw [holo_signs_code096]
    decide
  · exact Or.inr rfl

theorem holo_row_code096_index011 :
    HoloNaturalRow directData (96 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 96 11 965 (sortPair 16 29) (-1)
  · change directData.holoMaps[96]!.pairNumbers[11]! = 965
    rw [holo_numbers_code096]
    decide
  · exact row_decode_of_list_query directData 965 (sortPair 16 29) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 16 29) 2 0 2 6 96
      masks016 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[96]!.signs[11]! = (-1)
    rw [holo_signs_code096]
    decide
  · exact Or.inr rfl

theorem holo_row_code096_index012 :
    HoloNaturalRow directData (96 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 96 12 1158 (sortPair 20 28) 1
  · change directData.holoMaps[96]!.pairNumbers[12]! = 1158
    rw [holo_numbers_code096]
    decide
  · exact row_decode_of_list_query directData 1158 (sortPair 20 28) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 20 28) 6 0 6 6 96
      masks020 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[96]!.signs[12]! = 1
    rw [holo_signs_code096]
    decide
  · exact Or.inl rfl

theorem holo_row_code096_index013 :
    HoloNaturalRow directData (96 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 96 13 1203 (sortPair 21 27) 1
  · change directData.holoMaps[96]!.pairNumbers[13]! = 1203
    rw [holo_numbers_code096]
    decide
  · exact row_decode_of_list_query directData 1203 (sortPair 21 27) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 21 27) 6 4 6 2 96
      masks021 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[96]!.signs[13]! = 1
    rw [holo_signs_code096]
    decide
  · exact Or.inl rfl

theorem holo_rows_code096 :
    ∀ i : Fin ((holoCoordinates directData).gram 96).dimension,
      HoloRowSound directData (96 : Fin 256) i := by
  apply holo_rows_of_natural directData 96 14 holo_dimension_code096
  intro j
  fin_cases j
  · exact holo_row_code096_index000
  · exact holo_row_code096_index001
  · exact holo_row_code096_index002
  · exact holo_row_code096_index003
  · exact holo_row_code096_index004
  · exact holo_row_code096_index005
  · exact holo_row_code096_index006
  · exact holo_row_code096_index007
  · exact holo_row_code096_index008
  · exact holo_row_code096_index009
  · exact holo_row_code096_index010
  · exact holo_row_code096_index011
  · exact holo_row_code096_index012
  · exact holo_row_code096_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code096_index000 :
    MixedNaturalRow directData (96 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 96 0 36 (0,36) 1
  · change directData.mixedMaps[96]!.pairNumbers[0]! = 36
    rw [mixed_numbers_code096]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (0,36) 0 0 0 6 96
      masks000 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[96]!.signs[0]! = 1
    rw [mixed_signs_code096]
    decide
  · exact Or.inl rfl

theorem mixed_row_code096_index001 :
    MixedNaturalRow directData (96 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 96 1 834 (12,30) 1
  · change directData.mixedMaps[96]!.pairNumbers[1]! = 834
    rw [mixed_numbers_code096]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (12,30) 0 4 0 2 96
      masks012 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[96]!.signs[1]! = 1
    rw [mixed_signs_code096]
    decide
  · exact Or.inl rfl

theorem mixed_row_code096_index002 :
    MixedNaturalRow directData (96 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 96 2 902 (13,31) 1
  · change directData.mixedMaps[96]!.pairNumbers[2]! = 902
    rw [mixed_numbers_code096]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (13,31) 8 4 8 2 96
      masks013 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[96]!.signs[2]! = 1
    rw [mixed_signs_code096]
    decide
  · exact Or.inl rfl

theorem mixed_row_code096_index003 :
    MixedNaturalRow directData (96 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 96 3 970 (14,32) 1
  · change directData.mixedMaps[96]!.pairNumbers[3]! = 970
    rw [mixed_numbers_code096]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (14,32) 8 12 8 10 96
      masks014 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[96]!.signs[3]! = 1
    rw [mixed_signs_code096]
    decide
  · exact Or.inl rfl

theorem mixed_row_code096_index004 :
    MixedNaturalRow directData (96 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 96 4 1038 (15,33) 1
  · change directData.mixedMaps[96]!.pairNumbers[4]! = 1038
    rw [mixed_numbers_code096]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (15,33) 0 12 0 10 96
      masks015 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[96]!.signs[4]! = 1
    rw [mixed_signs_code096]
    decide
  · exact Or.inl rfl

theorem mixed_row_code096_index005 :
    MixedNaturalRow directData (96 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 96 5 2927 (43,46) 1
  · change directData.mixedMaps[96]!.pairNumbers[5]! = 2927
    rw [mixed_numbers_code096]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (43,46) 1 4 1 2 96
      masks043 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[96]!.signs[5]! = 1
    rw [mixed_signs_code096]
    decide
  · exact Or.inl rfl

theorem mixed_row_code096_index006 :
    MixedNaturalRow directData (96 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 96 6 3607 (53,56) 1
  · change directData.mixedMaps[96]!.pairNumbers[6]! = 3607
    rw [mixed_numbers_code096]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (53,56) 1 5 1 3 96
      masks053 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[96]!.signs[6]! = 1
    rw [mixed_signs_code096]
    decide
  · exact Or.inl rfl

theorem mixed_row_code096_index007 :
    MixedNaturalRow directData (96 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 96 7 4287 (63,66) 1
  · change directData.mixedMaps[96]!.pairNumbers[7]! = 4287
    rw [mixed_numbers_code096]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (63,66) 0 5 0 3 96
      masks063 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[96]!.signs[7]! = 1
    rw [mixed_signs_code096]
    decide
  · exact Or.inl rfl

theorem mixed_row_code096_index008 :
    MixedNaturalRow directData (96 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 96 8 570 (8,34) (-1)
  · change directData.mixedMaps[96]!.pairNumbers[8]! = 570
    rw [mixed_numbers_code096]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (8,34) 4 4 4 2 96
      masks008 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[96]!.signs[8]! = (-1)
    rw [mixed_signs_code096]
    decide
  · exact Or.inr rfl

theorem mixed_row_code096_index009 :
    MixedNaturalRow directData (96 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 96 9 303 (4,35) (-1)
  · change directData.mixedMaps[96]!.pairNumbers[9]! = 303
    rw [mixed_numbers_code096]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (4,35) 4 0 4 6 96
      masks004 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[96]!.signs[9]! = (-1)
    rw [mixed_signs_code096]
    decide
  · exact Or.inr rfl

theorem mixed_row_code096_index010 :
    MixedNaturalRow directData (96 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 96 10 2022 (30,12) 1
  · change directData.mixedMaps[96]!.pairNumbers[10]! = 2022
    rw [mixed_numbers_code096]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (30,12) 0 2 0 4 96
      masks030 masks012 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[96]!.signs[10]! = 1
    rw [mixed_signs_code096]
    decide
  · exact Or.inl rfl

theorem mixed_row_code096_index011 :
    MixedNaturalRow directData (96 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 96 11 2090 (31,13) 1
  · change directData.mixedMaps[96]!.pairNumbers[11]! = 2090
    rw [mixed_numbers_code096]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (31,13) 8 2 8 4 96
      masks031 masks013 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[96]!.signs[11]! = 1
    rw [mixed_signs_code096]
    decide
  · exact Or.inl rfl

theorem mixed_row_code096_index012 :
    MixedNaturalRow directData (96 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 96 12 2158 (32,14) 1
  · change directData.mixedMaps[96]!.pairNumbers[12]! = 2158
    rw [mixed_numbers_code096]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (32,14) 8 10 8 12 96
      masks032 masks014 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[96]!.signs[12]! = 1
    rw [mixed_signs_code096]
    decide
  · exact Or.inl rfl

theorem mixed_row_code096_index013 :
    MixedNaturalRow directData (96 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 96 13 2226 (33,15) 1
  · change directData.mixedMaps[96]!.pairNumbers[13]! = 2226
    rw [mixed_numbers_code096]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (33,15) 0 10 0 12 96
      masks033 masks015 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[96]!.signs[13]! = 1
    rw [mixed_signs_code096]
    decide
  · exact Or.inl rfl

theorem mixed_row_code096_index014 :
    MixedNaturalRow directData (96 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 96 14 3125 (46,43) 1
  · change directData.mixedMaps[96]!.pairNumbers[14]! = 3125
    rw [mixed_numbers_code096]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (46,43) 1 2 1 4 96
      masks046 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[96]!.signs[14]! = 1
    rw [mixed_signs_code096]
    decide
  · exact Or.inl rfl

theorem mixed_row_code096_index015 :
    MixedNaturalRow directData (96 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 96 15 3805 (56,53) 1
  · change directData.mixedMaps[96]!.pairNumbers[15]! = 3805
    rw [mixed_numbers_code096]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (56,53) 1 3 1 5 96
      masks056 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[96]!.signs[15]! = 1
    rw [mixed_signs_code096]
    decide
  · exact Or.inl rfl

theorem mixed_row_code096_index016 :
    MixedNaturalRow directData (96 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 96 16 4485 (66,63) 1
  · change directData.mixedMaps[96]!.pairNumbers[16]! = 4485
    rw [mixed_numbers_code096]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (66,63) 0 3 0 5 96
      masks066 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[96]!.signs[16]! = 1
    rw [mixed_signs_code096]
    decide
  · exact Or.inl rfl

theorem mixed_row_code096_index017 :
    MixedNaturalRow directData (96 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 96 17 2412 (36,0) 1
  · change directData.mixedMaps[96]!.pairNumbers[17]! = 2412
    rw [mixed_numbers_code096]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (36,0) 0 6 0 0 96
      masks036 masks000 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[96]!.signs[17]! = 1
    rw [mixed_signs_code096]
    decide
  · exact Or.inl rfl

theorem mixed_row_code096_index018 :
    MixedNaturalRow directData (96 : Fin 256) 18 := by
  apply mixed_natural_row_of_queries directData 96 18 2349 (35,4) (-1)
  · change directData.mixedMaps[96]!.pairNumbers[18]! = 2349
    rw [mixed_numbers_code096]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (35,4) 4 6 4 0 96
      masks035 masks004 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[96]!.signs[18]! = (-1)
    rw [mixed_signs_code096]
    decide
  · exact Or.inr rfl

theorem mixed_row_code096_index019 :
    MixedNaturalRow directData (96 : Fin 256) 19 := by
  apply mixed_natural_row_of_queries directData 96 19 2286 (34,8) (-1)
  · change directData.mixedMaps[96]!.pairNumbers[19]! = 2286
    rw [mixed_numbers_code096]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (34,8) 4 2 4 4 96
      masks034 masks008 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[96]!.signs[19]! = (-1)
    rw [mixed_signs_code096]
    decide
  · exact Or.inr rfl

theorem mixed_row_code096_index020 :
    MixedNaturalRow directData (96 : Fin 256) 20 := by
  apply mixed_natural_row_of_queries directData 96 20 1563 (23,22) (-1)
  · change directData.mixedMaps[96]!.pairNumbers[20]! = 1563
    rw [mixed_numbers_code096]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (23,22) 2 2 2 4 96
      masks023 masks022 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[96]!.signs[20]! = (-1)
    rw [mixed_signs_code096]
    decide
  · exact Or.inr rfl

theorem mixed_row_code096_index021 :
    MixedNaturalRow directData (96 : Fin 256) 21 := by
  apply mixed_natural_row_of_queries directData 96 21 1959 (29,16) (-1)
  · change directData.mixedMaps[96]!.pairNumbers[21]! = 1959
    rw [mixed_numbers_code096]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (29,16) 2 6 2 0 96
      masks029 masks016 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[96]!.signs[21]! = (-1)
    rw [mixed_signs_code096]
    decide
  · exact Or.inr rfl

theorem mixed_row_code096_index022 :
    MixedNaturalRow directData (96 : Fin 256) 22 := by
  apply mixed_natural_row_of_queries directData 96 22 1896 (28,20) 1
  · change directData.mixedMaps[96]!.pairNumbers[22]! = 1896
    rw [mixed_numbers_code096]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (28,20) 6 6 6 0 96
      masks028 masks020 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[96]!.signs[22]! = 1
    rw [mixed_signs_code096]
    decide
  · exact Or.inl rfl

theorem mixed_row_code096_index023 :
    MixedNaturalRow directData (96 : Fin 256) 23 := by
  apply mixed_natural_row_of_queries directData 96 23 1830 (27,21) 1
  · change directData.mixedMaps[96]!.pairNumbers[23]! = 1830
    rw [mixed_numbers_code096]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (27,21) 6 2 6 4 96
      masks027 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[96]!.signs[23]! = 1
    rw [mixed_signs_code096]
    decide
  · exact Or.inl rfl

theorem mixed_row_code096_index024 :
    MixedNaturalRow directData (96 : Fin 256) 24 := by
  apply mixed_natural_row_of_queries directData 96 24 1101 (16,29) (-1)
  · change directData.mixedMaps[96]!.pairNumbers[24]! = 1101
    rw [mixed_numbers_code096]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (16,29) 2 0 2 6 96
      masks016 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[96]!.signs[24]! = (-1)
    rw [mixed_signs_code096]
    decide
  · exact Or.inr rfl

theorem mixed_row_code096_index025 :
    MixedNaturalRow directData (96 : Fin 256) 25 := by
  apply mixed_natural_row_of_queries directData 96 25 1497 (22,23) (-1)
  · change directData.mixedMaps[96]!.pairNumbers[25]! = 1497
    rw [mixed_numbers_code096]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (22,23) 2 4 2 2 96
      masks022 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[96]!.signs[25]! = (-1)
    rw [mixed_signs_code096]
    decide
  · exact Or.inr rfl

theorem mixed_row_code096_index026 :
    MixedNaturalRow directData (96 : Fin 256) 26 := by
  apply mixed_natural_row_of_queries directData 96 26 1434 (21,27) 1
  · change directData.mixedMaps[96]!.pairNumbers[26]! = 1434
    rw [mixed_numbers_code096]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (21,27) 6 4 6 2 96
      masks021 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[96]!.signs[26]! = 1
    rw [mixed_signs_code096]
    decide
  · exact Or.inl rfl

theorem mixed_row_code096_index027 :
    MixedNaturalRow directData (96 : Fin 256) 27 := by
  apply mixed_natural_row_of_queries directData 96 27 1368 (20,28) 1
  · change directData.mixedMaps[96]!.pairNumbers[27]! = 1368
    rw [mixed_numbers_code096]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (20,28) 6 0 6 6 96
      masks020 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[96]!.signs[27]! = 1
    rw [mixed_signs_code096]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code096 :
    ∀ i : Fin ((mixedCoordinates directData).gram 96).dimension,
      MixedRowSound directData (96 : Fin 256) i := by
  apply mixed_rows_of_natural directData 96 28 mixed_dimension_code096
  intro j
  fin_cases j
  · exact mixed_row_code096_index000
  · exact mixed_row_code096_index001
  · exact mixed_row_code096_index002
  · exact mixed_row_code096_index003
  · exact mixed_row_code096_index004
  · exact mixed_row_code096_index005
  · exact mixed_row_code096_index006
  · exact mixed_row_code096_index007
  · exact mixed_row_code096_index008
  · exact mixed_row_code096_index009
  · exact mixed_row_code096_index010
  · exact mixed_row_code096_index011
  · exact mixed_row_code096_index012
  · exact mixed_row_code096_index013
  · exact mixed_row_code096_index014
  · exact mixed_row_code096_index015
  · exact mixed_row_code096_index016
  · exact mixed_row_code096_index017
  · exact mixed_row_code096_index018
  · exact mixed_row_code096_index019
  · exact mixed_row_code096_index020
  · exact mixed_row_code096_index021
  · exact mixed_row_code096_index022
  · exact mixed_row_code096_index023
  · exact mixed_row_code096_index024
  · exact mixed_row_code096_index025
  · exact mixed_row_code096_index026
  · exact mixed_row_code096_index027

end PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data
