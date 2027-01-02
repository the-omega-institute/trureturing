/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/RowsPart04
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/RowsPart04.holo_row_code100_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes096Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code100_index000 :
    HoloNaturalRow directData (100 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 100 0 35 (sortPair 0 35) 1
  · change directData.holoMaps[100]!.pairNumbers[0]! = 35
    rw [holo_numbers_code100]
    decide
  · exact row_decode_of_list_query directData 35 (sortPair 0 35) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 35) 0 0 4 6 100
      masks000 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[100]!.signs[0]! = 1
    rw [holo_signs_code100]
    decide
  · exact Or.inl rfl

theorem holo_row_code100_index001 :
    HoloNaturalRow directData (100 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 100 1 530 (sortPair 8 30) 1
  · change directData.holoMaps[100]!.pairNumbers[1]! = 530
    rw [holo_numbers_code100]
    decide
  · exact row_decode_of_list_query directData 530 (sortPair 8 30) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 8 30) 4 4 0 2 100
      masks008 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[100]!.signs[1]! = 1
    rw [holo_signs_code100]
    decide
  · exact Or.inl rfl

theorem holo_row_code100_index002 :
    HoloNaturalRow directData (100 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 100 2 589 (sortPair 9 31) 1
  · change directData.holoMaps[100]!.pairNumbers[2]! = 589
    rw [holo_numbers_code100]
    decide
  · exact row_decode_of_list_query directData 589 (sortPair 9 31) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 9 31) 12 4 8 2 100
      masks009 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[100]!.signs[2]! = 1
    rw [holo_signs_code100]
    decide
  · exact Or.inl rfl

theorem holo_row_code100_index003 :
    HoloNaturalRow directData (100 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 100 3 647 (sortPair 10 32) 1
  · change directData.holoMaps[100]!.pairNumbers[3]! = 647
    rw [holo_numbers_code100]
    decide
  · exact row_decode_of_list_query directData 647 (sortPair 10 32) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 32) 12 12 8 10 100
      masks010 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[100]!.signs[3]! = 1
    rw [holo_signs_code100]
    decide
  · exact Or.inl rfl

theorem holo_row_code100_index004 :
    HoloNaturalRow directData (100 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 100 4 704 (sortPair 11 33) 1
  · change directData.holoMaps[100]!.pairNumbers[4]! = 704
    rw [holo_numbers_code100]
    decide
  · exact row_decode_of_list_query directData 704 (sortPair 11 33) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 33) 4 12 0 10 100
      masks011 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[100]!.signs[4]! = 1
    rw [holo_signs_code100]
    decide
  · exact Or.inl rfl

theorem holo_row_code100_index005 :
    HoloNaturalRow directData (100 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 100 5 1957 (sortPair 42 46) 1
  · change directData.holoMaps[100]!.pairNumbers[5]! = 1957
    rw [holo_numbers_code100]
    decide
  · exact row_decode_of_list_query directData 1957 (sortPair 42 46) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 42 46) 5 4 1 2 100
      masks042 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[100]!.signs[5]! = 1
    rw [holo_signs_code100]
    decide
  · exact Or.inl rfl

theorem holo_row_code100_index006 :
    HoloNaturalRow directData (100 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 100 6 2162 (sortPair 52 56) 1
  · change directData.holoMaps[100]!.pairNumbers[6]! = 2162
    rw [holo_numbers_code100]
    decide
  · exact row_decode_of_list_query directData 2162 (sortPair 52 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 52 56) 5 5 1 3 100
      masks052 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[100]!.signs[6]! = 1
    rw [holo_signs_code100]
    decide
  · exact Or.inl rfl

theorem holo_row_code100_index007 :
    HoloNaturalRow directData (100 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 100 7 2267 (sortPair 62 66) 1
  · change directData.holoMaps[100]!.pairNumbers[7]! = 2267
    rw [holo_numbers_code100]
    decide
  · exact row_decode_of_list_query directData 2267 (sortPair 62 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 62 66) 4 5 0 3 100
      masks062 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[100]!.signs[7]! = 1
    rw [holo_signs_code100]
    decide
  · exact Or.inl rfl

theorem holo_row_code100_index008 :
    HoloNaturalRow directData (100 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 100 8 294 (sortPair 4 36) (-1)
  · change directData.holoMaps[100]!.pairNumbers[8]! = 294
    rw [holo_numbers_code100]
    decide
  · exact row_decode_of_list_query directData 294 (sortPair 4 36) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 36) 4 0 0 6 100
      masks004 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[100]!.signs[8]! = (-1)
    rw [holo_signs_code100]
    decide
  · exact Or.inr rfl

theorem holo_row_code100_index009 :
    HoloNaturalRow directData (100 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 100 9 760 (sortPair 12 34) (-1)
  · change directData.holoMaps[100]!.pairNumbers[9]! = 760
    rw [holo_numbers_code100]
    decide
  · exact row_decode_of_list_query directData 760 (sortPair 12 34) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 12 34) 0 4 4 2 100
      masks012 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[100]!.signs[9]! = (-1)
    rw [holo_signs_code100]
    decide
  · exact Or.inr rfl

theorem holo_row_code100_index010 :
    HoloNaturalRow directData (100 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 100 10 1199 (sortPair 21 23) (-1)
  · change directData.holoMaps[100]!.pairNumbers[10]! = 1199
    rw [holo_numbers_code100]
    decide
  · exact row_decode_of_list_query directData 1199 (sortPair 21 23) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 21 23) 6 4 2 2 100
      masks021 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[100]!.signs[10]! = (-1)
    rw [holo_signs_code100]
    decide
  · exact Or.inr rfl

theorem holo_row_code100_index011 :
    HoloNaturalRow directData (100 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 100 11 964 (sortPair 16 28) (-1)
  · change directData.holoMaps[100]!.pairNumbers[11]! = 964
    rw [holo_numbers_code100]
    decide
  · exact row_decode_of_list_query directData 964 (sortPair 16 28) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 16 28) 2 0 6 6 100
      masks016 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[100]!.signs[11]! = (-1)
    rw [holo_signs_code100]
    decide
  · exact Or.inr rfl

theorem holo_row_code100_index012 :
    HoloNaturalRow directData (100 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 100 12 1248 (sortPair 22 27) 1
  · change directData.holoMaps[100]!.pairNumbers[12]! = 1248
    rw [holo_numbers_code100]
    decide
  · exact row_decode_of_list_query directData 1248 (sortPair 22 27) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 22 27) 2 4 6 2 100
      masks022 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[100]!.signs[12]! = 1
    rw [holo_signs_code100]
    decide
  · exact Or.inl rfl

theorem holo_row_code100_index013 :
    HoloNaturalRow directData (100 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 100 13 1159 (sortPair 20 29) 1
  · change directData.holoMaps[100]!.pairNumbers[13]! = 1159
    rw [holo_numbers_code100]
    decide
  · exact row_decode_of_list_query directData 1159 (sortPair 20 29) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 20 29) 6 0 2 6 100
      masks020 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[100]!.signs[13]! = 1
    rw [holo_signs_code100]
    decide
  · exact Or.inl rfl

theorem holo_rows_code100 :
    ∀ i : Fin ((holoCoordinates directData).gram 100).dimension,
      HoloRowSound directData (100 : Fin 256) i := by
  apply holo_rows_of_natural directData 100 14 holo_dimension_code100
  intro j
  fin_cases j
  · exact holo_row_code100_index000
  · exact holo_row_code100_index001
  · exact holo_row_code100_index002
  · exact holo_row_code100_index003
  · exact holo_row_code100_index004
  · exact holo_row_code100_index005
  · exact holo_row_code100_index006
  · exact holo_row_code100_index007
  · exact holo_row_code100_index008
  · exact holo_row_code100_index009
  · exact holo_row_code100_index010
  · exact holo_row_code100_index011
  · exact holo_row_code100_index012
  · exact holo_row_code100_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code100_index000 :
    MixedNaturalRow directData (100 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 100 0 35 (0,35) 1
  · change directData.mixedMaps[100]!.pairNumbers[0]! = 35
    rw [mixed_numbers_code100]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (0,35) 0 0 4 6 100
      masks000 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[100]!.signs[0]! = 1
    rw [mixed_signs_code100]
    decide
  · exact Or.inl rfl

theorem mixed_row_code100_index001 :
    MixedNaturalRow directData (100 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 100 1 566 (8,30) 1
  · change directData.mixedMaps[100]!.pairNumbers[1]! = 566
    rw [mixed_numbers_code100]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (8,30) 4 4 0 2 100
      masks008 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[100]!.signs[1]! = 1
    rw [mixed_signs_code100]
    decide
  · exact Or.inl rfl

theorem mixed_row_code100_index002 :
    MixedNaturalRow directData (100 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 100 2 634 (9,31) 1
  · change directData.mixedMaps[100]!.pairNumbers[2]! = 634
    rw [mixed_numbers_code100]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (9,31) 12 4 8 2 100
      masks009 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[100]!.signs[2]! = 1
    rw [mixed_signs_code100]
    decide
  · exact Or.inl rfl

theorem mixed_row_code100_index003 :
    MixedNaturalRow directData (100 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 100 3 702 (10,32) 1
  · change directData.mixedMaps[100]!.pairNumbers[3]! = 702
    rw [mixed_numbers_code100]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (10,32) 12 12 8 10 100
      masks010 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[100]!.signs[3]! = 1
    rw [mixed_signs_code100]
    decide
  · exact Or.inl rfl

theorem mixed_row_code100_index004 :
    MixedNaturalRow directData (100 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 100 4 770 (11,33) 1
  · change directData.mixedMaps[100]!.pairNumbers[4]! = 770
    rw [mixed_numbers_code100]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (11,33) 4 12 0 10 100
      masks011 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[100]!.signs[4]! = 1
    rw [mixed_signs_code100]
    decide
  · exact Or.inl rfl

theorem mixed_row_code100_index005 :
    MixedNaturalRow directData (100 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 100 5 2860 (42,46) 1
  · change directData.mixedMaps[100]!.pairNumbers[5]! = 2860
    rw [mixed_numbers_code100]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (42,46) 5 4 1 2 100
      masks042 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[100]!.signs[5]! = 1
    rw [mixed_signs_code100]
    decide
  · exact Or.inl rfl

theorem mixed_row_code100_index006 :
    MixedNaturalRow directData (100 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 100 6 3540 (52,56) 1
  · change directData.mixedMaps[100]!.pairNumbers[6]! = 3540
    rw [mixed_numbers_code100]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (52,56) 5 5 1 3 100
      masks052 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[100]!.signs[6]! = 1
    rw [mixed_signs_code100]
    decide
  · exact Or.inl rfl

theorem mixed_row_code100_index007 :
    MixedNaturalRow directData (100 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 100 7 4220 (62,66) 1
  · change directData.mixedMaps[100]!.pairNumbers[7]! = 4220
    rw [mixed_numbers_code100]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (62,66) 4 5 0 3 100
      masks062 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[100]!.signs[7]! = 1
    rw [mixed_signs_code100]
    decide
  · exact Or.inl rfl

theorem mixed_row_code100_index008 :
    MixedNaturalRow directData (100 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 100 8 304 (4,36) (-1)
  · change directData.mixedMaps[100]!.pairNumbers[8]! = 304
    rw [mixed_numbers_code100]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (4,36) 4 0 0 6 100
      masks004 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[100]!.signs[8]! = (-1)
    rw [mixed_signs_code100]
    decide
  · exact Or.inr rfl

theorem mixed_row_code100_index009 :
    MixedNaturalRow directData (100 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 100 9 838 (12,34) (-1)
  · change directData.mixedMaps[100]!.pairNumbers[9]! = 838
    rw [mixed_numbers_code100]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (12,34) 0 4 4 2 100
      masks012 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[100]!.signs[9]! = (-1)
    rw [mixed_signs_code100]
    decide
  · exact Or.inr rfl

theorem mixed_row_code100_index010 :
    MixedNaturalRow directData (100 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 100 10 2018 (30,8) 1
  · change directData.mixedMaps[100]!.pairNumbers[10]! = 2018
    rw [mixed_numbers_code100]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (30,8) 0 2 4 4 100
      masks030 masks008 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[100]!.signs[10]! = 1
    rw [mixed_signs_code100]
    decide
  · exact Or.inl rfl

theorem mixed_row_code100_index011 :
    MixedNaturalRow directData (100 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 100 11 2086 (31,9) 1
  · change directData.mixedMaps[100]!.pairNumbers[11]! = 2086
    rw [mixed_numbers_code100]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (31,9) 8 2 12 4 100
      masks031 masks009 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[100]!.signs[11]! = 1
    rw [mixed_signs_code100]
    decide
  · exact Or.inl rfl

theorem mixed_row_code100_index012 :
    MixedNaturalRow directData (100 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 100 12 2154 (32,10) 1
  · change directData.mixedMaps[100]!.pairNumbers[12]! = 2154
    rw [mixed_numbers_code100]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (32,10) 8 10 12 12 100
      masks032 masks010 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[100]!.signs[12]! = 1
    rw [mixed_signs_code100]
    decide
  · exact Or.inl rfl

theorem mixed_row_code100_index013 :
    MixedNaturalRow directData (100 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 100 13 2222 (33,11) 1
  · change directData.mixedMaps[100]!.pairNumbers[13]! = 2222
    rw [mixed_numbers_code100]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (33,11) 0 10 4 12 100
      masks033 masks011 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[100]!.signs[13]! = 1
    rw [mixed_signs_code100]
    decide
  · exact Or.inl rfl

theorem mixed_row_code100_index014 :
    MixedNaturalRow directData (100 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 100 14 3124 (46,42) 1
  · change directData.mixedMaps[100]!.pairNumbers[14]! = 3124
    rw [mixed_numbers_code100]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (46,42) 1 2 5 4 100
      masks046 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[100]!.signs[14]! = 1
    rw [mixed_signs_code100]
    decide
  · exact Or.inl rfl

theorem mixed_row_code100_index015 :
    MixedNaturalRow directData (100 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 100 15 3804 (56,52) 1
  · change directData.mixedMaps[100]!.pairNumbers[15]! = 3804
    rw [mixed_numbers_code100]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (56,52) 1 3 5 5 100
      masks056 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[100]!.signs[15]! = 1
    rw [mixed_signs_code100]
    decide
  · exact Or.inl rfl

theorem mixed_row_code100_index016 :
    MixedNaturalRow directData (100 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 100 16 4484 (66,62) 1
  · change directData.mixedMaps[100]!.pairNumbers[16]! = 4484
    rw [mixed_numbers_code100]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (66,62) 0 3 4 5 100
      masks066 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[100]!.signs[16]! = 1
    rw [mixed_signs_code100]
    decide
  · exact Or.inl rfl

theorem mixed_row_code100_index017 :
    MixedNaturalRow directData (100 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 100 17 2345 (35,0) 1
  · change directData.mixedMaps[100]!.pairNumbers[17]! = 2345
    rw [mixed_numbers_code100]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (35,0) 4 6 0 0 100
      masks035 masks000 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[100]!.signs[17]! = 1
    rw [mixed_signs_code100]
    decide
  · exact Or.inl rfl

theorem mixed_row_code100_index018 :
    MixedNaturalRow directData (100 : Fin 256) 18 := by
  apply mixed_natural_row_of_queries directData 100 18 2290 (34,12) (-1)
  · change directData.mixedMaps[100]!.pairNumbers[18]! = 2290
    rw [mixed_numbers_code100]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (34,12) 4 2 0 4 100
      masks034 masks012 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[100]!.signs[18]! = (-1)
    rw [mixed_signs_code100]
    decide
  · exact Or.inr rfl

theorem mixed_row_code100_index019 :
    MixedNaturalRow directData (100 : Fin 256) 19 := by
  apply mixed_natural_row_of_queries directData 100 19 2416 (36,4) (-1)
  · change directData.mixedMaps[100]!.pairNumbers[19]! = 2416
    rw [mixed_numbers_code100]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (36,4) 0 6 4 0 100
      masks036 masks004 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[100]!.signs[19]! = (-1)
    rw [mixed_signs_code100]
    decide
  · exact Or.inr rfl

theorem mixed_row_code100_index020 :
    MixedNaturalRow directData (100 : Fin 256) 20 := by
  apply mixed_natural_row_of_queries directData 100 20 1562 (23,21) (-1)
  · change directData.mixedMaps[100]!.pairNumbers[20]! = 1562
    rw [mixed_numbers_code100]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (23,21) 2 2 6 4 100
      masks023 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[100]!.signs[20]! = (-1)
    rw [mixed_signs_code100]
    decide
  · exact Or.inr rfl

theorem mixed_row_code100_index021 :
    MixedNaturalRow directData (100 : Fin 256) 21 := by
  apply mixed_natural_row_of_queries directData 100 21 1892 (28,16) (-1)
  · change directData.mixedMaps[100]!.pairNumbers[21]! = 1892
    rw [mixed_numbers_code100]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (28,16) 6 6 2 0 100
      masks028 masks016 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[100]!.signs[21]! = (-1)
    rw [mixed_signs_code100]
    decide
  · exact Or.inr rfl

theorem mixed_row_code100_index022 :
    MixedNaturalRow directData (100 : Fin 256) 22 := by
  apply mixed_natural_row_of_queries directData 100 22 1831 (27,22) 1
  · change directData.mixedMaps[100]!.pairNumbers[22]! = 1831
    rw [mixed_numbers_code100]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (27,22) 6 2 2 4 100
      masks027 masks022 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[100]!.signs[22]! = 1
    rw [mixed_signs_code100]
    decide
  · exact Or.inl rfl

theorem mixed_row_code100_index023 :
    MixedNaturalRow directData (100 : Fin 256) 23 := by
  apply mixed_natural_row_of_queries directData 100 23 1963 (29,20) 1
  · change directData.mixedMaps[100]!.pairNumbers[23]! = 1963
    rw [mixed_numbers_code100]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (29,20) 2 6 6 0 100
      masks029 masks020 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[100]!.signs[23]! = 1
    rw [mixed_signs_code100]
    decide
  · exact Or.inl rfl

theorem mixed_row_code100_index024 :
    MixedNaturalRow directData (100 : Fin 256) 24 := by
  apply mixed_natural_row_of_queries directData 100 24 1100 (16,28) (-1)
  · change directData.mixedMaps[100]!.pairNumbers[24]! = 1100
    rw [mixed_numbers_code100]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (16,28) 2 0 6 6 100
      masks016 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[100]!.signs[24]! = (-1)
    rw [mixed_signs_code100]
    decide
  · exact Or.inr rfl

theorem mixed_row_code100_index025 :
    MixedNaturalRow directData (100 : Fin 256) 25 := by
  apply mixed_natural_row_of_queries directData 100 25 1430 (21,23) (-1)
  · change directData.mixedMaps[100]!.pairNumbers[25]! = 1430
    rw [mixed_numbers_code100]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (21,23) 6 4 2 2 100
      masks021 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[100]!.signs[25]! = (-1)
    rw [mixed_signs_code100]
    decide
  · exact Or.inr rfl

theorem mixed_row_code100_index026 :
    MixedNaturalRow directData (100 : Fin 256) 26 := by
  apply mixed_natural_row_of_queries directData 100 26 1369 (20,29) 1
  · change directData.mixedMaps[100]!.pairNumbers[26]! = 1369
    rw [mixed_numbers_code100]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (20,29) 6 0 2 6 100
      masks020 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[100]!.signs[26]! = 1
    rw [mixed_signs_code100]
    decide
  · exact Or.inl rfl

theorem mixed_row_code100_index027 :
    MixedNaturalRow directData (100 : Fin 256) 27 := by
  apply mixed_natural_row_of_queries directData 100 27 1501 (22,27) 1
  · change directData.mixedMaps[100]!.pairNumbers[27]! = 1501
    rw [mixed_numbers_code100]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (22,27) 2 4 6 2 100
      masks022 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[100]!.signs[27]! = 1
    rw [mixed_signs_code100]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code100 :
    ∀ i : Fin ((mixedCoordinates directData).gram 100).dimension,
      MixedRowSound directData (100 : Fin 256) i := by
  apply mixed_rows_of_natural directData 100 28 mixed_dimension_code100
  intro j
  fin_cases j
  · exact mixed_row_code100_index000
  · exact mixed_row_code100_index001
  · exact mixed_row_code100_index002
  · exact mixed_row_code100_index003
  · exact mixed_row_code100_index004
  · exact mixed_row_code100_index005
  · exact mixed_row_code100_index006
  · exact mixed_row_code100_index007
  · exact mixed_row_code100_index008
  · exact mixed_row_code100_index009
  · exact mixed_row_code100_index010
  · exact mixed_row_code100_index011
  · exact mixed_row_code100_index012
  · exact mixed_row_code100_index013
  · exact mixed_row_code100_index014
  · exact mixed_row_code100_index015
  · exact mixed_row_code100_index016
  · exact mixed_row_code100_index017
  · exact mixed_row_code100_index018
  · exact mixed_row_code100_index019
  · exact mixed_row_code100_index020
  · exact mixed_row_code100_index021
  · exact mixed_row_code100_index022
  · exact mixed_row_code100_index023
  · exact mixed_row_code100_index024
  · exact mixed_row_code100_index025
  · exact mixed_row_code100_index026
  · exact mixed_row_code100_index027

end PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data
