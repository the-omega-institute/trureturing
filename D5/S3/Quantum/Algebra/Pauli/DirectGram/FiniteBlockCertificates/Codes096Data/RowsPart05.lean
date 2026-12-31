/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/RowsPart05
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/RowsPart05.holo_row_code101_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes096Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code101_index000 :
    HoloNaturalRow directData (101 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 101 0 546 (sortPair 8 46) 1
  · change directData.holoMaps[101]!.pairNumbers[0]! = 546
    rw [holo_numbers_code101]
    decide
  · exact row_decode_of_list_query directData 546 (sortPair 8 46) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 8 46) 4 4 1 2 101
      masks008 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[101]!.signs[0]! = 1
    rw [holo_signs_code101]
    decide
  · exact Or.inl rfl

theorem holo_row_code101_index001 :
    HoloNaturalRow directData (101 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 101 1 1587 (sortPair 30 42) 1
  · change directData.holoMaps[101]!.pairNumbers[1]! = 1587
    rw [holo_numbers_code101]
    decide
  · exact row_decode_of_list_query directData 1587 (sortPair 30 42) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 30 42) 0 2 5 4 101
      masks030 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[101]!.signs[1]! = 1
    rw [holo_signs_code101]
    decide
  · exact Or.inl rfl

theorem holo_row_code101_index002 :
    HoloNaturalRow directData (101 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 101 2 1752 (sortPair 35 37) 1
  · change directData.holoMaps[101]!.pairNumbers[2]! = 1752
    rw [holo_numbers_code101]
    decide
  · exact row_decode_of_list_query directData 1752 (sortPair 35 37) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 35 37) 4 6 1 0 101
      masks035 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[101]!.signs[2]! = 1
    rw [holo_signs_code101]
    decide
  · exact Or.inl rfl

theorem holo_row_code101_index003 :
    HoloNaturalRow directData (101 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 101 3 1726 (sortPair 34 43) (-1)
  · change directData.holoMaps[101]!.pairNumbers[3]! = 1726
    rw [holo_numbers_code101]
    decide
  · exact row_decode_of_list_query directData 1726 (sortPair 34 43) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 34 43) 4 2 1 4 101
      masks034 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[101]!.signs[3]! = (-1)
    rw [holo_signs_code101]
    decide
  · exact Or.inr rfl

theorem holo_row_code101_index004 :
    HoloNaturalRow directData (101 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 101 4 1787 (sortPair 36 41) (-1)
  · change directData.holoMaps[101]!.pairNumbers[4]! = 1787
    rw [holo_numbers_code101]
    decide
  · exact row_decode_of_list_query directData 1787 (sortPair 36 41) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 36 41) 0 6 5 0 101
      masks036 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[101]!.signs[4]! = (-1)
    rw [holo_signs_code101]
    decide
  · exact Or.inr rfl

theorem holo_row_code101_index005 :
    HoloNaturalRow directData (101 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 101 5 1514 (sortPair 28 44) (-1)
  · change directData.holoMaps[101]!.pairNumbers[5]! = 1514
    rw [holo_numbers_code101]
    decide
  · exact row_decode_of_list_query directData 1514 (sortPair 28 44) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 28 44) 6 6 3 0 101
      masks028 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[101]!.signs[5]! = (-1)
    rw [holo_signs_code101]
    decide
  · exact Or.inr rfl

theorem holo_row_code101_index006 :
    HoloNaturalRow directData (101 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 101 6 1221 (sortPair 21 45) (-1)
  · change directData.holoMaps[101]!.pairNumbers[6]! = 1221
    rw [holo_numbers_code101]
    decide
  · exact row_decode_of_list_query directData 1221 (sortPair 21 45) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 21 45) 6 4 3 2 101
      masks021 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[101]!.signs[6]! = (-1)
    rw [holo_signs_code101]
    decide
  · exact Or.inr rfl

theorem holo_row_code101_index007 :
    HoloNaturalRow directData (101 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 101 7 2172 (sortPair 52 66) 1
  · change directData.holoMaps[101]!.pairNumbers[7]! = 2172
    rw [holo_numbers_code101]
    decide
  · exact row_decode_of_list_query directData 2172 (sortPair 52 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 52 66) 5 5 0 3 101
      masks052 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[101]!.signs[7]! = 1
    rw [holo_signs_code101]
    decide
  · exact Or.inl rfl

theorem holo_row_code101_index008 :
    HoloNaturalRow directData (101 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 101 8 2218 (sortPair 56 62) 1
  · change directData.holoMaps[101]!.pairNumbers[8]! = 2218
    rw [holo_numbers_code101]
    decide
  · exact row_decode_of_list_query directData 2218 (sortPair 56 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 56 62) 1 3 4 5 101
      masks056 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[101]!.signs[8]! = 1
    rw [holo_signs_code101]
    decide
  · exact Or.inl rfl

theorem holo_rows_code101 :
    ∀ i : Fin ((holoCoordinates directData).gram 101).dimension,
      HoloRowSound directData (101 : Fin 256) i := by
  apply holo_rows_of_natural directData 101 9 holo_dimension_code101
  intro j
  fin_cases j
  · exact holo_row_code101_index000
  · exact holo_row_code101_index001
  · exact holo_row_code101_index002
  · exact holo_row_code101_index003
  · exact holo_row_code101_index004
  · exact holo_row_code101_index005
  · exact holo_row_code101_index006
  · exact holo_row_code101_index007
  · exact holo_row_code101_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code101_index000 :
    MixedNaturalRow directData (101 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 101 0 582 (8,46) 1
  · change directData.mixedMaps[101]!.pairNumbers[0]! = 582
    rw [mixed_numbers_code101]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (8,46) 4 4 1 2 101
      masks008 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[101]!.signs[0]! = 1
    rw [mixed_signs_code101]
    decide
  · exact Or.inl rfl

theorem mixed_row_code101_index001 :
    MixedNaturalRow directData (101 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 101 1 2052 (30,42) 1
  · change directData.mixedMaps[101]!.pairNumbers[1]! = 2052
    rw [mixed_numbers_code101]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (30,42) 0 2 5 4 101
      masks030 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[101]!.signs[1]! = 1
    rw [mixed_signs_code101]
    decide
  · exact Or.inl rfl

theorem mixed_row_code101_index002 :
    MixedNaturalRow directData (101 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 101 2 2382 (35,37) 1
  · change directData.mixedMaps[101]!.pairNumbers[2]! = 2382
    rw [mixed_numbers_code101]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (35,37) 4 6 1 0 101
      masks035 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[101]!.signs[2]! = 1
    rw [mixed_signs_code101]
    decide
  · exact Or.inl rfl

theorem mixed_row_code101_index003 :
    MixedNaturalRow directData (101 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 101 3 2321 (34,43) (-1)
  · change directData.mixedMaps[101]!.pairNumbers[3]! = 2321
    rw [mixed_numbers_code101]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (34,43) 4 2 1 4 101
      masks034 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[101]!.signs[3]! = (-1)
    rw [mixed_signs_code101]
    decide
  · exact Or.inr rfl

theorem mixed_row_code101_index004 :
    MixedNaturalRow directData (101 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 101 4 2453 (36,41) (-1)
  · change directData.mixedMaps[101]!.pairNumbers[4]! = 2453
    rw [mixed_numbers_code101]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (36,41) 0 6 5 0 101
      masks036 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[101]!.signs[4]! = (-1)
    rw [mixed_signs_code101]
    decide
  · exact Or.inr rfl

theorem mixed_row_code101_index005 :
    MixedNaturalRow directData (101 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 101 5 1920 (28,44) (-1)
  · change directData.mixedMaps[101]!.pairNumbers[5]! = 1920
    rw [mixed_numbers_code101]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (28,44) 6 6 3 0 101
      masks028 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[101]!.signs[5]! = (-1)
    rw [mixed_signs_code101]
    decide
  · exact Or.inr rfl

theorem mixed_row_code101_index006 :
    MixedNaturalRow directData (101 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 101 6 1452 (21,45) (-1)
  · change directData.mixedMaps[101]!.pairNumbers[6]! = 1452
    rw [mixed_numbers_code101]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (21,45) 6 4 3 2 101
      masks021 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[101]!.signs[6]! = (-1)
    rw [mixed_signs_code101]
    decide
  · exact Or.inr rfl

theorem mixed_row_code101_index007 :
    MixedNaturalRow directData (101 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 101 7 2514 (37,35) 1
  · change directData.mixedMaps[101]!.pairNumbers[7]! = 2514
    rw [mixed_numbers_code101]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (37,35) 1 0 4 6 101
      masks037 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[101]!.signs[7]! = 1
    rw [mixed_signs_code101]
    decide
  · exact Or.inl rfl

theorem mixed_row_code101_index008 :
    MixedNaturalRow directData (101 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 101 8 2844 (42,30) 1
  · change directData.mixedMaps[101]!.pairNumbers[8]! = 2844
    rw [mixed_numbers_code101]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (42,30) 5 4 0 2 101
      masks042 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[101]!.signs[8]! = 1
    rw [mixed_signs_code101]
    decide
  · exact Or.inl rfl

theorem mixed_row_code101_index009 :
    MixedNaturalRow directData (101 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 101 9 2783 (41,36) (-1)
  · change directData.mixedMaps[101]!.pairNumbers[9]! = 2783
    rw [mixed_numbers_code101]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (41,36) 5 0 0 6 101
      masks041 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[101]!.signs[9]! = (-1)
    rw [mixed_signs_code101]
    decide
  · exact Or.inr rfl

theorem mixed_row_code101_index010 :
    MixedNaturalRow directData (101 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 101 10 2915 (43,34) (-1)
  · change directData.mixedMaps[101]!.pairNumbers[10]! = 2915
    rw [mixed_numbers_code101]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (43,34) 1 4 4 2 101
      masks043 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[101]!.signs[10]! = (-1)
    rw [mixed_signs_code101]
    decide
  · exact Or.inr rfl

theorem mixed_row_code101_index011 :
    MixedNaturalRow directData (101 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 101 11 3090 (46,8) 1
  · change directData.mixedMaps[101]!.pairNumbers[11]! = 3090
    rw [mixed_numbers_code101]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (46,8) 1 2 4 4 101
      masks046 masks008 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[101]!.signs[11]! = 1
    rw [mixed_signs_code101]
    decide
  · exact Or.inl rfl

theorem mixed_row_code101_index012 :
    MixedNaturalRow directData (101 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 101 12 3036 (45,21) (-1)
  · change directData.mixedMaps[101]!.pairNumbers[12]! = 3036
    rw [mixed_numbers_code101]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (45,21) 3 2 6 4 101
      masks045 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[101]!.signs[12]! = (-1)
    rw [mixed_signs_code101]
    decide
  · exact Or.inr rfl

theorem mixed_row_code101_index013 :
    MixedNaturalRow directData (101 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 101 13 2976 (44,28) (-1)
  · change directData.mixedMaps[101]!.pairNumbers[13]! = 2976
    rw [mixed_numbers_code101]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (44,28) 3 0 6 6 101
      masks044 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[101]!.signs[13]! = (-1)
    rw [mixed_signs_code101]
    decide
  · exact Or.inr rfl

theorem mixed_row_code101_index014 :
    MixedNaturalRow directData (101 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 101 14 3550 (52,66) 1
  · change directData.mixedMaps[101]!.pairNumbers[14]! = 3550
    rw [mixed_numbers_code101]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (52,66) 5 5 0 3 101
      masks052 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[101]!.signs[14]! = 1
    rw [mixed_signs_code101]
    decide
  · exact Or.inl rfl

theorem mixed_row_code101_index015 :
    MixedNaturalRow directData (101 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 101 15 3814 (56,62) 1
  · change directData.mixedMaps[101]!.pairNumbers[15]! = 3814
    rw [mixed_numbers_code101]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (56,62) 1 3 4 5 101
      masks056 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[101]!.signs[15]! = 1
    rw [mixed_signs_code101]
    decide
  · exact Or.inl rfl

theorem mixed_row_code101_index016 :
    MixedNaturalRow directData (101 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 101 16 4210 (62,56) 1
  · change directData.mixedMaps[101]!.pairNumbers[16]! = 4210
    rw [mixed_numbers_code101]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (62,56) 4 5 1 3 101
      masks062 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[101]!.signs[16]! = 1
    rw [mixed_signs_code101]
    decide
  · exact Or.inl rfl

theorem mixed_row_code101_index017 :
    MixedNaturalRow directData (101 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 101 17 4474 (66,52) 1
  · change directData.mixedMaps[101]!.pairNumbers[17]! = 4474
    rw [mixed_numbers_code101]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (66,52) 0 3 5 5 101
      masks066 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[101]!.signs[17]! = 1
    rw [mixed_signs_code101]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code101 :
    ∀ i : Fin ((mixedCoordinates directData).gram 101).dimension,
      MixedRowSound directData (101 : Fin 256) i := by
  apply mixed_rows_of_natural directData 101 18 mixed_dimension_code101
  intro j
  fin_cases j
  · exact mixed_row_code101_index000
  · exact mixed_row_code101_index001
  · exact mixed_row_code101_index002
  · exact mixed_row_code101_index003
  · exact mixed_row_code101_index004
  · exact mixed_row_code101_index005
  · exact mixed_row_code101_index006
  · exact mixed_row_code101_index007
  · exact mixed_row_code101_index008
  · exact mixed_row_code101_index009
  · exact mixed_row_code101_index010
  · exact mixed_row_code101_index011
  · exact mixed_row_code101_index012
  · exact mixed_row_code101_index013
  · exact mixed_row_code101_index014
  · exact mixed_row_code101_index015
  · exact mixed_row_code101_index016
  · exact mixed_row_code101_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data
