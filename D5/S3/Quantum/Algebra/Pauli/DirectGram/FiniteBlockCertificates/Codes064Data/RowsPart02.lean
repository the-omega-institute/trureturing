/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/RowsPart02
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/RowsPart02.holo_row_code067_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes064Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code067_index000 :
    HoloNaturalRow directData (67 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 67 0 770 (sortPair 12 44) 1
  · change directData.holoMaps[67]!.pairNumbers[0]! = 770
    rw [holo_numbers_code067]
    decide
  · exact row_decode_of_list_query directData 770 (sortPair 12 44) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 12 44) 0 4 3 0 67
      masks012 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[67]!.signs[0]! = 1
    rw [holo_signs_code067]
    decide
  · exact Or.inl rfl

theorem holo_row_code067_index001 :
    HoloNaturalRow directData (67 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 67 1 979 (sortPair 16 43) 1
  · change directData.holoMaps[67]!.pairNumbers[1]! = 979
    rw [holo_numbers_code067]
    decide
  · exact row_decode_of_list_query directData 979 (sortPair 16 43) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 16 43) 2 0 1 4 67
      masks016 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[67]!.signs[1]! = 1
    rw [holo_signs_code067]
    decide
  · exact Or.inl rfl

theorem holo_row_code067_index002 :
    HoloNaturalRow directData (67 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 67 2 1258 (sortPair 22 37) 1
  · change directData.holoMaps[67]!.pairNumbers[2]! = 1258
    rw [holo_numbers_code067]
    decide
  · exact row_decode_of_list_query directData 1258 (sortPair 22 37) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 22 37) 2 4 1 0 67
      masks022 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[67]!.signs[2]! = 1
    rw [holo_signs_code067]
    decide
  · exact Or.inl rfl

theorem holo_row_code067_index003 :
    HoloNaturalRow directData (67 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 67 3 1217 (sortPair 21 41) (-1)
  · change directData.holoMaps[67]!.pairNumbers[3]! = 1217
    rw [holo_numbers_code067]
    decide
  · exact row_decode_of_list_query directData 1217 (sortPair 21 41) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 21 41) 6 4 5 0 67
      masks021 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[67]!.signs[3]! = (-1)
    rw [holo_signs_code067]
    decide
  · exact Or.inr rfl

theorem holo_row_code067_index004 :
    HoloNaturalRow directData (67 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 67 4 1172 (sortPair 20 42) (-1)
  · change directData.holoMaps[67]!.pairNumbers[4]! = 1172
    rw [holo_numbers_code067]
    decide
  · exact row_decode_of_list_query directData 1172 (sortPair 20 42) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 20 42) 6 0 5 4 67
      masks020 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[67]!.signs[4]! = (-1)
    rw [holo_signs_code067]
    decide
  · exact Or.inr rfl

theorem holo_row_code067_index005 :
    HoloNaturalRow directData (67 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 67 5 1554 (sortPair 29 46) 1
  · change directData.holoMaps[67]!.pairNumbers[5]! = 1554
    rw [holo_numbers_code067]
    decide
  · exact row_decode_of_list_query directData 1554 (sortPair 29 46) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 29 46) 2 6 1 2 67
      masks029 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[67]!.signs[5]! = 1
    rw [holo_signs_code067]
    decide
  · exact Or.inl rfl

theorem holo_row_code067_index006 :
    HoloNaturalRow directData (67 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 67 6 1791 (sortPair 36 45) 1
  · change directData.holoMaps[67]!.pairNumbers[6]! = 1791
    rw [holo_numbers_code067]
    decide
  · exact row_decode_of_list_query directData 1791 (sortPair 36 45) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 36 45) 0 6 3 2 67
      masks036 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[67]!.signs[6]! = 1
    rw [holo_signs_code067]
    decide
  · exact Or.inl rfl

theorem holo_row_code067_index007 :
    HoloNaturalRow directData (67 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 67 7 2184 (sortPair 53 64) 1
  · change directData.holoMaps[67]!.pairNumbers[7]! = 2184
    rw [holo_numbers_code067]
    decide
  · exact row_decode_of_list_query directData 2184 (sortPair 53 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 53 64) 1 5 2 1 67
      masks053 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[67]!.signs[7]! = 1
    rw [holo_signs_code067]
    decide
  · exact Or.inl rfl

theorem holo_row_code067_index008 :
    HoloNaturalRow directData (67 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 67 8 2196 (sortPair 54 63) 1
  · change directData.holoMaps[67]!.pairNumbers[8]! = 2196
    rw [holo_numbers_code067]
    decide
  · exact row_decode_of_list_query directData 2196 (sortPair 54 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 54 63) 3 1 0 5 67
      masks054 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[67]!.signs[8]! = 1
    rw [holo_signs_code067]
    decide
  · exact Or.inl rfl

theorem holo_rows_code067 :
    ∀ i : Fin ((holoCoordinates directData).gram 67).dimension,
      HoloRowSound directData (67 : Fin 256) i := by
  apply holo_rows_of_natural directData 67 9 holo_dimension_code067
  intro j
  fin_cases j
  · exact holo_row_code067_index000
  · exact holo_row_code067_index001
  · exact holo_row_code067_index002
  · exact holo_row_code067_index003
  · exact holo_row_code067_index004
  · exact holo_row_code067_index005
  · exact holo_row_code067_index006
  · exact holo_row_code067_index007
  · exact holo_row_code067_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code067_index000 :
    MixedNaturalRow directData (67 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 67 0 848 (12,44) 1
  · change directData.mixedMaps[67]!.pairNumbers[0]! = 848
    rw [mixed_numbers_code067]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (12,44) 0 4 3 0 67
      masks012 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[67]!.signs[0]! = 1
    rw [mixed_signs_code067]
    decide
  · exact Or.inl rfl

theorem mixed_row_code067_index001 :
    MixedNaturalRow directData (67 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 67 1 1115 (16,43) 1
  · change directData.mixedMaps[67]!.pairNumbers[1]! = 1115
    rw [mixed_numbers_code067]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (16,43) 2 0 1 4 67
      masks016 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[67]!.signs[1]! = 1
    rw [mixed_signs_code067]
    decide
  · exact Or.inl rfl

theorem mixed_row_code067_index002 :
    MixedNaturalRow directData (67 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 67 2 1511 (22,37) 1
  · change directData.mixedMaps[67]!.pairNumbers[2]! = 1511
    rw [mixed_numbers_code067]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (22,37) 2 4 1 0 67
      masks022 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[67]!.signs[2]! = 1
    rw [mixed_signs_code067]
    decide
  · exact Or.inl rfl

theorem mixed_row_code067_index003 :
    MixedNaturalRow directData (67 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 67 3 1448 (21,41) (-1)
  · change directData.mixedMaps[67]!.pairNumbers[3]! = 1448
    rw [mixed_numbers_code067]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (21,41) 6 4 5 0 67
      masks021 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[67]!.signs[3]! = (-1)
    rw [mixed_signs_code067]
    decide
  · exact Or.inr rfl

theorem mixed_row_code067_index004 :
    MixedNaturalRow directData (67 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 67 4 1382 (20,42) (-1)
  · change directData.mixedMaps[67]!.pairNumbers[4]! = 1382
    rw [mixed_numbers_code067]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (20,42) 6 0 5 4 67
      masks020 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[67]!.signs[4]! = (-1)
    rw [mixed_signs_code067]
    decide
  · exact Or.inr rfl

theorem mixed_row_code067_index005 :
    MixedNaturalRow directData (67 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 67 5 1989 (29,46) 1
  · change directData.mixedMaps[67]!.pairNumbers[5]! = 1989
    rw [mixed_numbers_code067]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (29,46) 2 6 1 2 67
      masks029 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[67]!.signs[5]! = 1
    rw [mixed_signs_code067]
    decide
  · exact Or.inl rfl

theorem mixed_row_code067_index006 :
    MixedNaturalRow directData (67 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 67 6 2457 (36,45) 1
  · change directData.mixedMaps[67]!.pairNumbers[6]! = 2457
    rw [mixed_numbers_code067]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (36,45) 0 6 3 2 67
      masks036 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[67]!.signs[6]! = 1
    rw [mixed_signs_code067]
    decide
  · exact Or.inl rfl

theorem mixed_row_code067_index007 :
    MixedNaturalRow directData (67 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 67 7 2501 (37,22) 1
  · change directData.mixedMaps[67]!.pairNumbers[7]! = 2501
    rw [mixed_numbers_code067]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (37,22) 1 0 2 4 67
      masks037 masks022 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[67]!.signs[7]! = 1
    rw [mixed_signs_code067]
    decide
  · exact Or.inl rfl

theorem mixed_row_code067_index008 :
    MixedNaturalRow directData (67 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 67 8 2897 (43,16) 1
  · change directData.mixedMaps[67]!.pairNumbers[8]! = 2897
    rw [mixed_numbers_code067]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (43,16) 1 4 2 0 67
      masks043 masks016 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[67]!.signs[8]! = 1
    rw [mixed_signs_code067]
    decide
  · exact Or.inl rfl

theorem mixed_row_code067_index009 :
    MixedNaturalRow directData (67 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 67 9 2834 (42,20) (-1)
  · change directData.mixedMaps[67]!.pairNumbers[9]! = 2834
    rw [mixed_numbers_code067]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (42,20) 5 4 6 0 67
      masks042 masks020 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[67]!.signs[9]! = (-1)
    rw [mixed_signs_code067]
    decide
  · exact Or.inr rfl

theorem mixed_row_code067_index010 :
    MixedNaturalRow directData (67 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 67 10 2768 (41,21) (-1)
  · change directData.mixedMaps[67]!.pairNumbers[10]! = 2768
    rw [mixed_numbers_code067]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (41,21) 5 0 6 4 67
      masks041 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[67]!.signs[10]! = (-1)
    rw [mixed_signs_code067]
    decide
  · exact Or.inr rfl

theorem mixed_row_code067_index011 :
    MixedNaturalRow directData (67 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 67 11 2960 (44,12) 1
  · change directData.mixedMaps[67]!.pairNumbers[11]! = 2960
    rw [mixed_numbers_code067]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (44,12) 3 0 0 4 67
      masks044 masks012 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[67]!.signs[11]! = 1
    rw [mixed_signs_code067]
    decide
  · exact Or.inl rfl

theorem mixed_row_code067_index012 :
    MixedNaturalRow directData (67 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 67 12 3051 (45,36) 1
  · change directData.mixedMaps[67]!.pairNumbers[12]! = 3051
    rw [mixed_numbers_code067]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (45,36) 3 2 0 6 67
      masks045 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[67]!.signs[12]! = 1
    rw [mixed_signs_code067]
    decide
  · exact Or.inl rfl

theorem mixed_row_code067_index013 :
    MixedNaturalRow directData (67 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 67 13 3111 (46,29) 1
  · change directData.mixedMaps[67]!.pairNumbers[13]! = 3111
    rw [mixed_numbers_code067]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (46,29) 1 2 2 6 67
      masks046 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[67]!.signs[13]! = 1
    rw [mixed_signs_code067]
    decide
  · exact Or.inl rfl

theorem mixed_row_code067_index014 :
    MixedNaturalRow directData (67 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 67 14 3615 (53,64) 1
  · change directData.mixedMaps[67]!.pairNumbers[14]! = 3615
    rw [mixed_numbers_code067]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (53,64) 1 5 2 1 67
      masks053 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[67]!.signs[14]! = 1
    rw [mixed_signs_code067]
    decide
  · exact Or.inl rfl

theorem mixed_row_code067_index015 :
    MixedNaturalRow directData (67 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 67 15 3681 (54,63) 1
  · change directData.mixedMaps[67]!.pairNumbers[15]! = 3681
    rw [mixed_numbers_code067]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (54,63) 3 1 0 5 67
      masks054 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[67]!.signs[15]! = 1
    rw [mixed_signs_code067]
    decide
  · exact Or.inl rfl

theorem mixed_row_code067_index016 :
    MixedNaturalRow directData (67 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 67 16 4275 (63,54) 1
  · change directData.mixedMaps[67]!.pairNumbers[16]! = 4275
    rw [mixed_numbers_code067]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (63,54) 0 5 3 1 67
      masks063 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[67]!.signs[16]! = 1
    rw [mixed_signs_code067]
    decide
  · exact Or.inl rfl

theorem mixed_row_code067_index017 :
    MixedNaturalRow directData (67 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 67 17 4341 (64,53) 1
  · change directData.mixedMaps[67]!.pairNumbers[17]! = 4341
    rw [mixed_numbers_code067]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (64,53) 2 1 1 5 67
      masks064 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[67]!.signs[17]! = 1
    rw [mixed_signs_code067]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code067 :
    ∀ i : Fin ((mixedCoordinates directData).gram 67).dimension,
      MixedRowSound directData (67 : Fin 256) i := by
  apply mixed_rows_of_natural directData 67 18 mixed_dimension_code067
  intro j
  fin_cases j
  · exact mixed_row_code067_index000
  · exact mixed_row_code067_index001
  · exact mixed_row_code067_index002
  · exact mixed_row_code067_index003
  · exact mixed_row_code067_index004
  · exact mixed_row_code067_index005
  · exact mixed_row_code067_index006
  · exact mixed_row_code067_index007
  · exact mixed_row_code067_index008
  · exact mixed_row_code067_index009
  · exact mixed_row_code067_index010
  · exact mixed_row_code067_index011
  · exact mixed_row_code067_index012
  · exact mixed_row_code067_index013
  · exact mixed_row_code067_index014
  · exact mixed_row_code067_index015
  · exact mixed_row_code067_index016
  · exact mixed_row_code067_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data
