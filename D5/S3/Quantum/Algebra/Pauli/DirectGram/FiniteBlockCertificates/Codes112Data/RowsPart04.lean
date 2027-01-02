/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/RowsPart04
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/RowsPart04.holo_row_code116_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes112Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code116_index000 :
    HoloNaturalRow directData (116 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 116 0 566 (sortPair 8 66) 1
  · change directData.holoMaps[116]!.pairNumbers[0]! = 566
    rw [holo_numbers_code116]
    decide
  · exact row_decode_of_list_query directData 566 (sortPair 8 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 8 66) 4 4 0 3 116
      masks008 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[116]!.signs[0]! = 1
    rw [holo_signs_code116]
    decide
  · exact Or.inl rfl

theorem holo_row_code116_index001 :
    HoloNaturalRow directData (116 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 116 1 1607 (sortPair 30 62) 1
  · change directData.holoMaps[116]!.pairNumbers[1]! = 1607
    rw [holo_numbers_code116]
    decide
  · exact row_decode_of_list_query directData 1607 (sortPair 30 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 30 62) 0 2 4 5 116
      masks030 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[116]!.signs[1]! = 1
    rw [holo_signs_code116]
    decide
  · exact Or.inl rfl

theorem holo_row_code116_index002 :
    HoloNaturalRow directData (116 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 116 2 1772 (sortPair 35 57) 1
  · change directData.holoMaps[116]!.pairNumbers[2]! = 1772
    rw [holo_numbers_code116]
    decide
  · exact row_decode_of_list_query directData 1772 (sortPair 35 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 35 57) 4 6 0 1 116
      masks035 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[116]!.signs[2]! = 1
    rw [holo_signs_code116]
    decide
  · exact Or.inl rfl

theorem holo_row_code116_index003 :
    HoloNaturalRow directData (116 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 116 3 1746 (sortPair 34 63) (-1)
  · change directData.holoMaps[116]!.pairNumbers[3]! = 1746
    rw [holo_numbers_code116]
    decide
  · exact row_decode_of_list_query directData 1746 (sortPair 34 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 34 63) 4 2 0 5 116
      masks034 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[116]!.signs[3]! = (-1)
    rw [holo_signs_code116]
    decide
  · exact Or.inr rfl

theorem holo_row_code116_index004 :
    HoloNaturalRow directData (116 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 116 4 1807 (sortPair 36 61) (-1)
  · change directData.holoMaps[116]!.pairNumbers[4]! = 1807
    rw [holo_numbers_code116]
    decide
  · exact row_decode_of_list_query directData 1807 (sortPair 36 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 36 61) 0 6 4 1 116
      masks036 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[116]!.signs[4]! = (-1)
    rw [holo_signs_code116]
    decide
  · exact Or.inr rfl

theorem holo_row_code116_index005 :
    HoloNaturalRow directData (116 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 116 5 1534 (sortPair 28 64) (-1)
  · change directData.holoMaps[116]!.pairNumbers[5]! = 1534
    rw [holo_numbers_code116]
    decide
  · exact row_decode_of_list_query directData 1534 (sortPair 28 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 28 64) 6 6 2 1 116
      masks028 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[116]!.signs[5]! = (-1)
    rw [holo_signs_code116]
    decide
  · exact Or.inr rfl

theorem holo_row_code116_index006 :
    HoloNaturalRow directData (116 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 116 6 1241 (sortPair 21 65) (-1)
  · change directData.holoMaps[116]!.pairNumbers[6]! = 1241
    rw [holo_numbers_code116]
    decide
  · exact row_decode_of_list_query directData 1241 (sortPair 21 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 21 65) 6 4 2 3 116
      masks021 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[116]!.signs[6]! = (-1)
    rw [holo_signs_code116]
    decide
  · exact Or.inr rfl

theorem holo_row_code116_index007 :
    HoloNaturalRow directData (116 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 116 7 2053 (sortPair 46 52) (-1)
  · change directData.holoMaps[116]!.pairNumbers[7]! = 2053
    rw [holo_numbers_code116]
    decide
  · exact row_decode_of_list_query directData 2053 (sortPair 46 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 46 52) 1 2 5 5 116
      masks046 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[116]!.signs[7]! = (-1)
    rw [holo_signs_code116]
    decide
  · exact Or.inr rfl

theorem holo_row_code116_index008 :
    HoloNaturalRow directData (116 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 116 8 1967 (sortPair 42 56) (-1)
  · change directData.holoMaps[116]!.pairNumbers[8]! = 1967
    rw [holo_numbers_code116]
    decide
  · exact row_decode_of_list_query directData 1967 (sortPair 42 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 42 56) 5 4 1 3 116
      masks042 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[116]!.signs[8]! = (-1)
    rw [holo_signs_code116]
    decide
  · exact Or.inr rfl

theorem holo_rows_code116 :
    ∀ i : Fin ((holoCoordinates directData).gram 116).dimension,
      HoloRowSound directData (116 : Fin 256) i := by
  apply holo_rows_of_natural directData 116 9 holo_dimension_code116
  intro j
  fin_cases j
  · exact holo_row_code116_index000
  · exact holo_row_code116_index001
  · exact holo_row_code116_index002
  · exact holo_row_code116_index003
  · exact holo_row_code116_index004
  · exact holo_row_code116_index005
  · exact holo_row_code116_index006
  · exact holo_row_code116_index007
  · exact holo_row_code116_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code116_index000 :
    MixedNaturalRow directData (116 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 116 0 602 (8,66) 1
  · change directData.mixedMaps[116]!.pairNumbers[0]! = 602
    rw [mixed_numbers_code116]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (8,66) 4 4 0 3 116
      masks008 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[116]!.signs[0]! = 1
    rw [mixed_signs_code116]
    decide
  · exact Or.inl rfl

theorem mixed_row_code116_index001 :
    MixedNaturalRow directData (116 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 116 1 2072 (30,62) 1
  · change directData.mixedMaps[116]!.pairNumbers[1]! = 2072
    rw [mixed_numbers_code116]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (30,62) 0 2 4 5 116
      masks030 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[116]!.signs[1]! = 1
    rw [mixed_signs_code116]
    decide
  · exact Or.inl rfl

theorem mixed_row_code116_index002 :
    MixedNaturalRow directData (116 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 116 2 2402 (35,57) 1
  · change directData.mixedMaps[116]!.pairNumbers[2]! = 2402
    rw [mixed_numbers_code116]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (35,57) 4 6 0 1 116
      masks035 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[116]!.signs[2]! = 1
    rw [mixed_signs_code116]
    decide
  · exact Or.inl rfl

theorem mixed_row_code116_index003 :
    MixedNaturalRow directData (116 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 116 3 2341 (34,63) (-1)
  · change directData.mixedMaps[116]!.pairNumbers[3]! = 2341
    rw [mixed_numbers_code116]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (34,63) 4 2 0 5 116
      masks034 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[116]!.signs[3]! = (-1)
    rw [mixed_signs_code116]
    decide
  · exact Or.inr rfl

theorem mixed_row_code116_index004 :
    MixedNaturalRow directData (116 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 116 4 2473 (36,61) (-1)
  · change directData.mixedMaps[116]!.pairNumbers[4]! = 2473
    rw [mixed_numbers_code116]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (36,61) 0 6 4 1 116
      masks036 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[116]!.signs[4]! = (-1)
    rw [mixed_signs_code116]
    decide
  · exact Or.inr rfl

theorem mixed_row_code116_index005 :
    MixedNaturalRow directData (116 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 116 5 1940 (28,64) (-1)
  · change directData.mixedMaps[116]!.pairNumbers[5]! = 1940
    rw [mixed_numbers_code116]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (28,64) 6 6 2 1 116
      masks028 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[116]!.signs[5]! = (-1)
    rw [mixed_signs_code116]
    decide
  · exact Or.inr rfl

theorem mixed_row_code116_index006 :
    MixedNaturalRow directData (116 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 116 6 1472 (21,65) (-1)
  · change directData.mixedMaps[116]!.pairNumbers[6]! = 1472
    rw [mixed_numbers_code116]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (21,65) 6 4 2 3 116
      masks021 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[116]!.signs[6]! = (-1)
    rw [mixed_signs_code116]
    decide
  · exact Or.inr rfl

theorem mixed_row_code116_index007 :
    MixedNaturalRow directData (116 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 116 7 3854 (57,35) 1
  · change directData.mixedMaps[116]!.pairNumbers[7]! = 3854
    rw [mixed_numbers_code116]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (57,35) 0 1 4 6 116
      masks057 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[116]!.signs[7]! = 1
    rw [mixed_signs_code116]
    decide
  · exact Or.inl rfl

theorem mixed_row_code116_index008 :
    MixedNaturalRow directData (116 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 116 8 4184 (62,30) 1
  · change directData.mixedMaps[116]!.pairNumbers[8]! = 4184
    rw [mixed_numbers_code116]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (62,30) 4 5 0 2 116
      masks062 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[116]!.signs[8]! = 1
    rw [mixed_signs_code116]
    decide
  · exact Or.inl rfl

theorem mixed_row_code116_index009 :
    MixedNaturalRow directData (116 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 116 9 4123 (61,36) (-1)
  · change directData.mixedMaps[116]!.pairNumbers[9]! = 4123
    rw [mixed_numbers_code116]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (61,36) 4 1 0 6 116
      masks061 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[116]!.signs[9]! = (-1)
    rw [mixed_signs_code116]
    decide
  · exact Or.inr rfl

theorem mixed_row_code116_index010 :
    MixedNaturalRow directData (116 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 116 10 4255 (63,34) (-1)
  · change directData.mixedMaps[116]!.pairNumbers[10]! = 4255
    rw [mixed_numbers_code116]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (63,34) 0 5 4 2 116
      masks063 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[116]!.signs[10]! = (-1)
    rw [mixed_signs_code116]
    decide
  · exact Or.inr rfl

theorem mixed_row_code116_index011 :
    MixedNaturalRow directData (116 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 116 11 4430 (66,8) 1
  · change directData.mixedMaps[116]!.pairNumbers[11]! = 4430
    rw [mixed_numbers_code116]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (66,8) 0 3 4 4 116
      masks066 masks008 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[116]!.signs[11]! = 1
    rw [mixed_signs_code116]
    decide
  · exact Or.inl rfl

theorem mixed_row_code116_index012 :
    MixedNaturalRow directData (116 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 116 12 4376 (65,21) (-1)
  · change directData.mixedMaps[116]!.pairNumbers[12]! = 4376
    rw [mixed_numbers_code116]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (65,21) 2 3 6 4 116
      masks065 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[116]!.signs[12]! = (-1)
    rw [mixed_signs_code116]
    decide
  · exact Or.inr rfl

theorem mixed_row_code116_index013 :
    MixedNaturalRow directData (116 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 116 13 4316 (64,28) (-1)
  · change directData.mixedMaps[116]!.pairNumbers[13]! = 4316
    rw [mixed_numbers_code116]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (64,28) 2 1 6 6 116
      masks064 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[116]!.signs[13]! = (-1)
    rw [mixed_signs_code116]
    decide
  · exact Or.inr rfl

theorem mixed_row_code116_index014 :
    MixedNaturalRow directData (116 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 116 14 3530 (52,46) (-1)
  · change directData.mixedMaps[116]!.pairNumbers[14]! = 3530
    rw [mixed_numbers_code116]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (52,46) 5 5 1 2 116
      masks052 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[116]!.signs[14]! = (-1)
    rw [mixed_signs_code116]
    decide
  · exact Or.inr rfl

theorem mixed_row_code116_index015 :
    MixedNaturalRow directData (116 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 116 15 3794 (56,42) (-1)
  · change directData.mixedMaps[116]!.pairNumbers[15]! = 3794
    rw [mixed_numbers_code116]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (56,42) 1 3 5 4 116
      masks056 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[116]!.signs[15]! = (-1)
    rw [mixed_signs_code116]
    decide
  · exact Or.inr rfl

theorem mixed_row_code116_index016 :
    MixedNaturalRow directData (116 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 116 16 2870 (42,56) (-1)
  · change directData.mixedMaps[116]!.pairNumbers[16]! = 2870
    rw [mixed_numbers_code116]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (42,56) 5 4 1 3 116
      masks042 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[116]!.signs[16]! = (-1)
    rw [mixed_signs_code116]
    decide
  · exact Or.inr rfl

theorem mixed_row_code116_index017 :
    MixedNaturalRow directData (116 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 116 17 3134 (46,52) (-1)
  · change directData.mixedMaps[116]!.pairNumbers[17]! = 3134
    rw [mixed_numbers_code116]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (46,52) 1 2 5 5 116
      masks046 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[116]!.signs[17]! = (-1)
    rw [mixed_signs_code116]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code116 :
    ∀ i : Fin ((mixedCoordinates directData).gram 116).dimension,
      MixedRowSound directData (116 : Fin 256) i := by
  apply mixed_rows_of_natural directData 116 18 mixed_dimension_code116
  intro j
  fin_cases j
  · exact mixed_row_code116_index000
  · exact mixed_row_code116_index001
  · exact mixed_row_code116_index002
  · exact mixed_row_code116_index003
  · exact mixed_row_code116_index004
  · exact mixed_row_code116_index005
  · exact mixed_row_code116_index006
  · exact mixed_row_code116_index007
  · exact mixed_row_code116_index008
  · exact mixed_row_code116_index009
  · exact mixed_row_code116_index010
  · exact mixed_row_code116_index011
  · exact mixed_row_code116_index012
  · exact mixed_row_code116_index013
  · exact mixed_row_code116_index014
  · exact mixed_row_code116_index015
  · exact mixed_row_code116_index016
  · exact mixed_row_code116_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data
