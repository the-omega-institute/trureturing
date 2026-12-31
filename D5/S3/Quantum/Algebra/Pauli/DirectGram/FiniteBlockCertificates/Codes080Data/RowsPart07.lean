/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/RowsPart07
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/RowsPart07.holo_row_code087_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes080Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code087_index000 :
    HoloNaturalRow directData (87 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 87 0 554 (sortPair 8 54) 1
  · change directData.holoMaps[87]!.pairNumbers[0]! = 554
    rw [holo_numbers_code087]
    decide
  · exact row_decode_of_list_query directData 554 (sortPair 8 54) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 8 54) 4 4 3 1 87
      masks008 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[87]!.signs[0]! = 1
    rw [holo_signs_code087]
    decide
  · exact Or.inl rfl

theorem holo_row_code087_index001 :
    HoloNaturalRow directData (87 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 87 1 988 (sortPair 16 52) 1
  · change directData.holoMaps[87]!.pairNumbers[1]! = 988
    rw [holo_numbers_code087]
    decide
  · exact row_decode_of_list_query directData 988 (sortPair 16 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 16 52) 2 0 5 5 87
      masks016 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[87]!.signs[1]! = 1
    rw [holo_signs_code087]
    decide
  · exact Or.inl rfl

theorem holo_row_code087_index002 :
    HoloNaturalRow directData (87 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 87 2 1223 (sortPair 21 47) 1
  · change directData.holoMaps[87]!.pairNumbers[2]! = 1223
    rw [holo_numbers_code087]
    decide
  · exact row_decode_of_list_query directData 1223 (sortPair 21 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 21 47) 6 4 1 1 87
      masks021 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[87]!.signs[2]! = 1
    rw [holo_signs_code087]
    decide
  · exact Or.inl rfl

theorem holo_row_code087_index003 :
    HoloNaturalRow directData (87 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 87 3 1183 (sortPair 20 53) (-1)
  · change directData.holoMaps[87]!.pairNumbers[3]! = 1183
    rw [holo_numbers_code087]
    decide
  · exact row_decode_of_list_query directData 1183 (sortPair 20 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 20 53) 6 0 1 5 87
      masks020 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[87]!.signs[3]! = (-1)
    rw [holo_signs_code087]
    decide
  · exact Or.inr rfl

theorem holo_row_code087_index004 :
    HoloNaturalRow directData (87 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 87 4 1272 (sortPair 22 51) (-1)
  · change directData.holoMaps[87]!.pairNumbers[4]! = 1272
    rw [holo_numbers_code087]
    decide
  · exact row_decode_of_list_query directData 1272 (sortPair 22 51) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 22 51) 2 4 5 1 87
      masks022 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[87]!.signs[4]! = (-1)
    rw [holo_signs_code087]
    decide
  · exact Or.inr rfl

theorem holo_row_code087_index005 :
    HoloNaturalRow directData (87 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 87 5 1526 (sortPair 28 56) 1
  · change directData.holoMaps[87]!.pairNumbers[5]! = 1526
    rw [holo_numbers_code087]
    decide
  · exact row_decode_of_list_query directData 1526 (sortPair 28 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 28 56) 6 6 1 3 87
      masks028 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[87]!.signs[5]! = 1
    rw [holo_signs_code087]
    decide
  · exact Or.inl rfl

theorem holo_row_code087_index006 :
    HoloNaturalRow directData (87 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 87 6 1770 (sortPair 35 55) 1
  · change directData.holoMaps[87]!.pairNumbers[6]! = 1770
    rw [holo_numbers_code087]
    decide
  · exact row_decode_of_list_query directData 1770 (sortPair 35 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 35 55) 4 6 3 3 87
      masks035 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[87]!.signs[6]! = 1
    rw [holo_signs_code087]
    decide
  · exact Or.inl rfl

theorem holo_row_code087_index007 :
    HoloNaturalRow directData (87 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 87 7 1975 (sortPair 42 64) (-1)
  · change directData.holoMaps[87]!.pairNumbers[7]! = 1975
    rw [holo_numbers_code087]
    decide
  · exact row_decode_of_list_query directData 1975 (sortPair 42 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 42 64) 5 4 2 1 87
      masks042 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[87]!.signs[7]! = (-1)
    rw [holo_signs_code087]
    decide
  · exact Or.inr rfl

theorem holo_row_code087_index008 :
    HoloNaturalRow directData (87 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 87 8 2020 (sortPair 44 62) (-1)
  · change directData.holoMaps[87]!.pairNumbers[8]! = 2020
    rw [holo_numbers_code087]
    decide
  · exact row_decode_of_list_query directData 2020 (sortPair 44 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 44 62) 3 0 4 5 87
      masks044 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[87]!.signs[8]! = (-1)
    rw [holo_signs_code087]
    decide
  · exact Or.inr rfl

theorem holo_rows_code087 :
    ∀ i : Fin ((holoCoordinates directData).gram 87).dimension,
      HoloRowSound directData (87 : Fin 256) i := by
  apply holo_rows_of_natural directData 87 9 holo_dimension_code087
  intro j
  fin_cases j
  · exact holo_row_code087_index000
  · exact holo_row_code087_index001
  · exact holo_row_code087_index002
  · exact holo_row_code087_index003
  · exact holo_row_code087_index004
  · exact holo_row_code087_index005
  · exact holo_row_code087_index006
  · exact holo_row_code087_index007
  · exact holo_row_code087_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code087_index000 :
    MixedNaturalRow directData (87 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 87 0 590 (8,54) 1
  · change directData.mixedMaps[87]!.pairNumbers[0]! = 590
    rw [mixed_numbers_code087]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (8,54) 4 4 3 1 87
      masks008 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[87]!.signs[0]! = 1
    rw [mixed_signs_code087]
    decide
  · exact Or.inl rfl

theorem mixed_row_code087_index001 :
    MixedNaturalRow directData (87 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 87 1 1124 (16,52) 1
  · change directData.mixedMaps[87]!.pairNumbers[1]! = 1124
    rw [mixed_numbers_code087]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (16,52) 2 0 5 5 87
      masks016 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[87]!.signs[1]! = 1
    rw [mixed_signs_code087]
    decide
  · exact Or.inl rfl

theorem mixed_row_code087_index002 :
    MixedNaturalRow directData (87 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 87 2 1454 (21,47) 1
  · change directData.mixedMaps[87]!.pairNumbers[2]! = 1454
    rw [mixed_numbers_code087]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (21,47) 6 4 1 1 87
      masks021 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[87]!.signs[2]! = 1
    rw [mixed_signs_code087]
    decide
  · exact Or.inl rfl

theorem mixed_row_code087_index003 :
    MixedNaturalRow directData (87 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 87 3 1393 (20,53) (-1)
  · change directData.mixedMaps[87]!.pairNumbers[3]! = 1393
    rw [mixed_numbers_code087]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (20,53) 6 0 1 5 87
      masks020 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[87]!.signs[3]! = (-1)
    rw [mixed_signs_code087]
    decide
  · exact Or.inr rfl

theorem mixed_row_code087_index004 :
    MixedNaturalRow directData (87 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 87 4 1525 (22,51) (-1)
  · change directData.mixedMaps[87]!.pairNumbers[4]! = 1525
    rw [mixed_numbers_code087]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (22,51) 2 4 5 1 87
      masks022 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[87]!.signs[4]! = (-1)
    rw [mixed_signs_code087]
    decide
  · exact Or.inr rfl

theorem mixed_row_code087_index005 :
    MixedNaturalRow directData (87 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 87 5 1932 (28,56) 1
  · change directData.mixedMaps[87]!.pairNumbers[5]! = 1932
    rw [mixed_numbers_code087]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (28,56) 6 6 1 3 87
      masks028 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[87]!.signs[5]! = 1
    rw [mixed_signs_code087]
    decide
  · exact Or.inl rfl

theorem mixed_row_code087_index006 :
    MixedNaturalRow directData (87 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 87 6 2400 (35,55) 1
  · change directData.mixedMaps[87]!.pairNumbers[6]! = 2400
    rw [mixed_numbers_code087]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (35,55) 4 6 3 3 87
      masks035 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[87]!.signs[6]! = 1
    rw [mixed_signs_code087]
    decide
  · exact Or.inl rfl

theorem mixed_row_code087_index007 :
    MixedNaturalRow directData (87 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 87 7 3170 (47,21) 1
  · change directData.mixedMaps[87]!.pairNumbers[7]! = 3170
    rw [mixed_numbers_code087]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (47,21) 1 1 6 4 87
      masks047 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[87]!.signs[7]! = 1
    rw [mixed_signs_code087]
    decide
  · exact Or.inl rfl

theorem mixed_row_code087_index008 :
    MixedNaturalRow directData (87 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 87 8 3500 (52,16) 1
  · change directData.mixedMaps[87]!.pairNumbers[8]! = 3500
    rw [mixed_numbers_code087]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (52,16) 5 5 2 0 87
      masks052 masks016 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[87]!.signs[8]! = 1
    rw [mixed_signs_code087]
    decide
  · exact Or.inl rfl

theorem mixed_row_code087_index009 :
    MixedNaturalRow directData (87 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 87 9 3439 (51,22) (-1)
  · change directData.mixedMaps[87]!.pairNumbers[9]! = 3439
    rw [mixed_numbers_code087]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (51,22) 5 1 2 4 87
      masks051 masks022 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[87]!.signs[9]! = (-1)
    rw [mixed_signs_code087]
    decide
  · exact Or.inr rfl

theorem mixed_row_code087_index010 :
    MixedNaturalRow directData (87 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 87 10 3571 (53,20) (-1)
  · change directData.mixedMaps[87]!.pairNumbers[10]! = 3571
    rw [mixed_numbers_code087]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (53,20) 1 5 6 0 87
      masks053 masks020 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[87]!.signs[10]! = (-1)
    rw [mixed_signs_code087]
    decide
  · exact Or.inr rfl

theorem mixed_row_code087_index011 :
    MixedNaturalRow directData (87 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 87 11 3626 (54,8) 1
  · change directData.mixedMaps[87]!.pairNumbers[11]! = 3626
    rw [mixed_numbers_code087]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (54,8) 3 1 4 4 87
      masks054 masks008 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[87]!.signs[11]! = 1
    rw [mixed_signs_code087]
    decide
  · exact Or.inl rfl

theorem mixed_row_code087_index012 :
    MixedNaturalRow directData (87 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 87 12 3720 (55,35) 1
  · change directData.mixedMaps[87]!.pairNumbers[12]! = 3720
    rw [mixed_numbers_code087]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (55,35) 3 3 4 6 87
      masks055 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[87]!.signs[12]! = 1
    rw [mixed_signs_code087]
    decide
  · exact Or.inl rfl

theorem mixed_row_code087_index013 :
    MixedNaturalRow directData (87 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 87 13 3780 (56,28) 1
  · change directData.mixedMaps[87]!.pairNumbers[13]! = 3780
    rw [mixed_numbers_code087]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (56,28) 1 3 6 6 87
      masks056 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[87]!.signs[13]! = 1
    rw [mixed_signs_code087]
    decide
  · exact Or.inl rfl

theorem mixed_row_code087_index014 :
    MixedNaturalRow directData (87 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 87 14 2878 (42,64) (-1)
  · change directData.mixedMaps[87]!.pairNumbers[14]! = 2878
    rw [mixed_numbers_code087]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (42,64) 5 4 2 1 87
      masks042 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[87]!.signs[14]! = (-1)
    rw [mixed_signs_code087]
    decide
  · exact Or.inr rfl

theorem mixed_row_code087_index015 :
    MixedNaturalRow directData (87 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 87 15 3010 (44,62) (-1)
  · change directData.mixedMaps[87]!.pairNumbers[15]! = 3010
    rw [mixed_numbers_code087]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (44,62) 3 0 4 5 87
      masks044 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[87]!.signs[15]! = (-1)
    rw [mixed_signs_code087]
    decide
  · exact Or.inr rfl

theorem mixed_row_code087_index016 :
    MixedNaturalRow directData (87 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 87 16 4198 (62,44) (-1)
  · change directData.mixedMaps[87]!.pairNumbers[16]! = 4198
    rw [mixed_numbers_code087]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (62,44) 4 5 3 0 87
      masks062 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[87]!.signs[16]! = (-1)
    rw [mixed_signs_code087]
    decide
  · exact Or.inr rfl

theorem mixed_row_code087_index017 :
    MixedNaturalRow directData (87 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 87 17 4330 (64,42) (-1)
  · change directData.mixedMaps[87]!.pairNumbers[17]! = 4330
    rw [mixed_numbers_code087]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (64,42) 2 1 5 4 87
      masks064 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[87]!.signs[17]! = (-1)
    rw [mixed_signs_code087]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code087 :
    ∀ i : Fin ((mixedCoordinates directData).gram 87).dimension,
      MixedRowSound directData (87 : Fin 256) i := by
  apply mixed_rows_of_natural directData 87 18 mixed_dimension_code087
  intro j
  fin_cases j
  · exact mixed_row_code087_index000
  · exact mixed_row_code087_index001
  · exact mixed_row_code087_index002
  · exact mixed_row_code087_index003
  · exact mixed_row_code087_index004
  · exact mixed_row_code087_index005
  · exact mixed_row_code087_index006
  · exact mixed_row_code087_index007
  · exact mixed_row_code087_index008
  · exact mixed_row_code087_index009
  · exact mixed_row_code087_index010
  · exact mixed_row_code087_index011
  · exact mixed_row_code087_index012
  · exact mixed_row_code087_index013
  · exact mixed_row_code087_index014
  · exact mixed_row_code087_index015
  · exact mixed_row_code087_index016
  · exact mixed_row_code087_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data
