/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/RowsPart05
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/RowsPart05.holo_row_code023_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes016Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code023_index000 :
    HoloNaturalRow directData (23 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 23 0 312 (sortPair 4 54) 1
  · change directData.holoMaps[23]!.pairNumbers[0]! = 312
    rw [holo_numbers_code023]
    decide
  · exact row_decode_of_list_query directData 312 (sortPair 4 54) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 54) 4 0 3 1 23
      masks004 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[23]!.signs[0]! = 1
    rw [holo_signs_code023]
    decide
  · exact Or.inl rfl

theorem holo_row_code023_index001 :
    HoloNaturalRow directData (23 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 23 1 987 (sortPair 16 51) 1
  · change directData.holoMaps[23]!.pairNumbers[1]! = 987
    rw [holo_numbers_code023]
    decide
  · exact row_decode_of_list_query directData 987 (sortPair 16 51) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 16 51) 2 0 5 1 23
      masks016 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[23]!.signs[1]! = 1
    rw [holo_signs_code023]
    decide
  · exact Or.inl rfl

theorem holo_row_code023_index002 :
    HoloNaturalRow directData (23 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 23 2 1177 (sortPair 20 47) 1
  · change directData.holoMaps[23]!.pairNumbers[2]! = 1177
    rw [holo_numbers_code023]
    decide
  · exact row_decode_of_list_query directData 1177 (sortPair 20 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 20 47) 6 0 1 1 23
      masks020 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[23]!.signs[2]! = 1
    rw [holo_signs_code023]
    decide
  · exact Or.inl rfl

theorem holo_row_code023_index003 :
    HoloNaturalRow directData (23 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 23 3 1229 (sortPair 21 53) 1
  · change directData.holoMaps[23]!.pairNumbers[3]! = 1229
    rw [holo_numbers_code023]
    decide
  · exact row_decode_of_list_query directData 1229 (sortPair 21 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 21 53) 6 4 1 5 23
      masks021 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[23]!.signs[3]! = 1
    rw [holo_signs_code023]
    decide
  · exact Or.inl rfl

theorem holo_row_code023_index004 :
    HoloNaturalRow directData (23 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 23 4 1273 (sortPair 22 52) 1
  · change directData.holoMaps[23]!.pairNumbers[4]! = 1273
    rw [holo_numbers_code023]
    decide
  · exact row_decode_of_list_query directData 1273 (sortPair 22 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 22 52) 2 4 5 5 23
      masks022 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[23]!.signs[4]! = 1
    rw [holo_signs_code023]
    decide
  · exact Or.inl rfl

theorem holo_row_code023_index005 :
    HoloNaturalRow directData (23 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 23 5 1487 (sortPair 27 56) 1
  · change directData.holoMaps[23]!.pairNumbers[5]! = 1487
    rw [holo_numbers_code023]
    decide
  · exact row_decode_of_list_query directData 1487 (sortPair 27 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 27 56) 6 2 1 3 23
      masks027 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[23]!.signs[5]! = 1
    rw [holo_signs_code023]
    decide
  · exact Or.inl rfl

theorem holo_row_code023_index006 :
    HoloNaturalRow directData (23 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 23 6 1738 (sortPair 34 55) 1
  · change directData.holoMaps[23]!.pairNumbers[6]! = 1738
    rw [holo_numbers_code023]
    decide
  · exact row_decode_of_list_query directData 1738 (sortPair 34 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 34 55) 4 2 3 3 23
      masks034 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[23]!.signs[6]! = 1
    rw [holo_signs_code023]
    decide
  · exact Or.inl rfl

theorem holo_row_code023_index007 :
    HoloNaturalRow directData (23 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 23 7 1950 (sortPair 41 64) (-1)
  · change directData.holoMaps[23]!.pairNumbers[7]! = 1950
    rw [holo_numbers_code023]
    decide
  · exact row_decode_of_list_query directData 1950 (sortPair 41 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 41 64) 5 0 2 1 23
      masks041 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[23]!.signs[7]! = (-1)
    rw [holo_signs_code023]
    decide
  · exact Or.inr rfl

theorem holo_row_code023_index008 :
    HoloNaturalRow directData (23 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 23 8 2019 (sortPair 44 61) (-1)
  · change directData.holoMaps[23]!.pairNumbers[8]! = 2019
    rw [holo_numbers_code023]
    decide
  · exact row_decode_of_list_query directData 2019 (sortPair 44 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 44 61) 3 0 4 1 23
      masks044 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[23]!.signs[8]! = (-1)
    rw [holo_signs_code023]
    decide
  · exact Or.inr rfl

theorem holo_rows_code023 :
    ∀ i : Fin ((holoCoordinates directData).gram 23).dimension,
      HoloRowSound directData (23 : Fin 256) i := by
  apply holo_rows_of_natural directData 23 9 holo_dimension_code023
  intro j
  fin_cases j
  · exact holo_row_code023_index000
  · exact holo_row_code023_index001
  · exact holo_row_code023_index002
  · exact holo_row_code023_index003
  · exact holo_row_code023_index004
  · exact holo_row_code023_index005
  · exact holo_row_code023_index006
  · exact holo_row_code023_index007
  · exact holo_row_code023_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code023_index000 :
    MixedNaturalRow directData (23 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 23 0 322 (4,54) 1
  · change directData.mixedMaps[23]!.pairNumbers[0]! = 322
    rw [mixed_numbers_code023]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (4,54) 4 0 3 1 23
      masks004 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[23]!.signs[0]! = 1
    rw [mixed_signs_code023]
    decide
  · exact Or.inl rfl

theorem mixed_row_code023_index001 :
    MixedNaturalRow directData (23 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 23 1 1123 (16,51) 1
  · change directData.mixedMaps[23]!.pairNumbers[1]! = 1123
    rw [mixed_numbers_code023]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (16,51) 2 0 5 1 23
      masks016 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[23]!.signs[1]! = 1
    rw [mixed_signs_code023]
    decide
  · exact Or.inl rfl

theorem mixed_row_code023_index002 :
    MixedNaturalRow directData (23 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 23 2 1387 (20,47) 1
  · change directData.mixedMaps[23]!.pairNumbers[2]! = 1387
    rw [mixed_numbers_code023]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (20,47) 6 0 1 1 23
      masks020 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[23]!.signs[2]! = 1
    rw [mixed_signs_code023]
    decide
  · exact Or.inl rfl

theorem mixed_row_code023_index003 :
    MixedNaturalRow directData (23 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 23 3 1460 (21,53) 1
  · change directData.mixedMaps[23]!.pairNumbers[3]! = 1460
    rw [mixed_numbers_code023]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (21,53) 6 4 1 5 23
      masks021 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[23]!.signs[3]! = 1
    rw [mixed_signs_code023]
    decide
  · exact Or.inl rfl

theorem mixed_row_code023_index004 :
    MixedNaturalRow directData (23 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 23 4 1526 (22,52) 1
  · change directData.mixedMaps[23]!.pairNumbers[4]! = 1526
    rw [mixed_numbers_code023]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (22,52) 2 4 5 5 23
      masks022 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[23]!.signs[4]! = 1
    rw [mixed_signs_code023]
    decide
  · exact Or.inl rfl

theorem mixed_row_code023_index005 :
    MixedNaturalRow directData (23 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 23 5 1865 (27,56) 1
  · change directData.mixedMaps[23]!.pairNumbers[5]! = 1865
    rw [mixed_numbers_code023]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (27,56) 6 2 1 3 23
      masks027 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[23]!.signs[5]! = 1
    rw [mixed_signs_code023]
    decide
  · exact Or.inl rfl

theorem mixed_row_code023_index006 :
    MixedNaturalRow directData (23 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 23 6 2333 (34,55) 1
  · change directData.mixedMaps[23]!.pairNumbers[6]! = 2333
    rw [mixed_numbers_code023]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (34,55) 4 2 3 3 23
      masks034 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[23]!.signs[6]! = 1
    rw [mixed_signs_code023]
    decide
  · exact Or.inl rfl

theorem mixed_row_code023_index007 :
    MixedNaturalRow directData (23 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 23 7 3169 (47,20) 1
  · change directData.mixedMaps[23]!.pairNumbers[7]! = 3169
    rw [mixed_numbers_code023]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (47,20) 1 1 6 0 23
      masks047 masks020 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[23]!.signs[7]! = 1
    rw [mixed_signs_code023]
    decide
  · exact Or.inl rfl

theorem mixed_row_code023_index008 :
    MixedNaturalRow directData (23 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 23 8 3433 (51,16) 1
  · change directData.mixedMaps[23]!.pairNumbers[8]! = 3433
    rw [mixed_numbers_code023]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (51,16) 5 1 2 0 23
      masks051 masks016 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[23]!.signs[8]! = 1
    rw [mixed_signs_code023]
    decide
  · exact Or.inl rfl

theorem mixed_row_code023_index009 :
    MixedNaturalRow directData (23 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 23 9 3506 (52,22) 1
  · change directData.mixedMaps[23]!.pairNumbers[9]! = 3506
    rw [mixed_numbers_code023]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (52,22) 5 5 2 4 23
      masks052 masks022 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[23]!.signs[9]! = 1
    rw [mixed_signs_code023]
    decide
  · exact Or.inl rfl

theorem mixed_row_code023_index010 :
    MixedNaturalRow directData (23 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 23 10 3572 (53,21) 1
  · change directData.mixedMaps[23]!.pairNumbers[10]! = 3572
    rw [mixed_numbers_code023]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (53,21) 1 5 6 4 23
      masks053 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[23]!.signs[10]! = 1
    rw [mixed_signs_code023]
    decide
  · exact Or.inl rfl

theorem mixed_row_code023_index011 :
    MixedNaturalRow directData (23 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 23 11 3622 (54,4) 1
  · change directData.mixedMaps[23]!.pairNumbers[11]! = 3622
    rw [mixed_numbers_code023]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (54,4) 3 1 4 0 23
      masks054 masks004 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[23]!.signs[11]! = 1
    rw [mixed_signs_code023]
    decide
  · exact Or.inl rfl

theorem mixed_row_code023_index012 :
    MixedNaturalRow directData (23 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 23 12 3719 (55,34) 1
  · change directData.mixedMaps[23]!.pairNumbers[12]! = 3719
    rw [mixed_numbers_code023]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (55,34) 3 3 4 2 23
      masks055 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[23]!.signs[12]! = 1
    rw [mixed_signs_code023]
    decide
  · exact Or.inl rfl

theorem mixed_row_code023_index013 :
    MixedNaturalRow directData (23 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 23 13 3779 (56,27) 1
  · change directData.mixedMaps[23]!.pairNumbers[13]! = 3779
    rw [mixed_numbers_code023]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (56,27) 1 3 6 2 23
      masks056 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[23]!.signs[13]! = 1
    rw [mixed_signs_code023]
    decide
  · exact Or.inl rfl

theorem mixed_row_code023_index014 :
    MixedNaturalRow directData (23 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 23 14 2811 (41,64) (-1)
  · change directData.mixedMaps[23]!.pairNumbers[14]! = 2811
    rw [mixed_numbers_code023]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (41,64) 5 0 2 1 23
      masks041 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[23]!.signs[14]! = (-1)
    rw [mixed_signs_code023]
    decide
  · exact Or.inr rfl

theorem mixed_row_code023_index015 :
    MixedNaturalRow directData (23 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 23 15 3009 (44,61) (-1)
  · change directData.mixedMaps[23]!.pairNumbers[15]! = 3009
    rw [mixed_numbers_code023]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (44,61) 3 0 4 1 23
      masks044 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[23]!.signs[15]! = (-1)
    rw [mixed_signs_code023]
    decide
  · exact Or.inr rfl

theorem mixed_row_code023_index016 :
    MixedNaturalRow directData (23 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 23 16 4131 (61,44) (-1)
  · change directData.mixedMaps[23]!.pairNumbers[16]! = 4131
    rw [mixed_numbers_code023]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (61,44) 4 1 3 0 23
      masks061 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[23]!.signs[16]! = (-1)
    rw [mixed_signs_code023]
    decide
  · exact Or.inr rfl

theorem mixed_row_code023_index017 :
    MixedNaturalRow directData (23 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 23 17 4329 (64,41) (-1)
  · change directData.mixedMaps[23]!.pairNumbers[17]! = 4329
    rw [mixed_numbers_code023]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (64,41) 2 1 5 0 23
      masks064 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[23]!.signs[17]! = (-1)
    rw [mixed_signs_code023]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code023 :
    ∀ i : Fin ((mixedCoordinates directData).gram 23).dimension,
      MixedRowSound directData (23 : Fin 256) i := by
  apply mixed_rows_of_natural directData 23 18 mixed_dimension_code023
  intro j
  fin_cases j
  · exact mixed_row_code023_index000
  · exact mixed_row_code023_index001
  · exact mixed_row_code023_index002
  · exact mixed_row_code023_index003
  · exact mixed_row_code023_index004
  · exact mixed_row_code023_index005
  · exact mixed_row_code023_index006
  · exact mixed_row_code023_index007
  · exact mixed_row_code023_index008
  · exact mixed_row_code023_index009
  · exact mixed_row_code023_index010
  · exact mixed_row_code023_index011
  · exact mixed_row_code023_index012
  · exact mixed_row_code023_index013
  · exact mixed_row_code023_index014
  · exact mixed_row_code023_index015
  · exact mixed_row_code023_index016
  · exact mixed_row_code023_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data
