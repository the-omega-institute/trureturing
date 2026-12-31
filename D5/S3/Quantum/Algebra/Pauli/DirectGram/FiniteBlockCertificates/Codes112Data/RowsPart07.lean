/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/RowsPart07
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/RowsPart07.holo_row_code119_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes112Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code119_index000 :
    HoloNaturalRow directData (119 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 119 0 555 (sortPair 8 55) 1
  · change directData.holoMaps[119]!.pairNumbers[0]! = 555
    rw [holo_numbers_code119]
    decide
  · exact row_decode_of_list_query directData 555 (sortPair 8 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 8 55) 4 4 3 3 119
      masks008 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[119]!.signs[0]! = 1
    rw [holo_signs_code119]
    decide
  · exact Or.inl rfl

theorem holo_row_code119_index001 :
    HoloNaturalRow directData (119 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 119 1 1317 (sortPair 23 52) 1
  · change directData.holoMaps[119]!.pairNumbers[1]! = 1317
    rw [holo_numbers_code119]
    decide
  · exact row_decode_of_list_query directData 1317 (sortPair 23 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 23 52) 2 2 5 5 119
      masks023 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[119]!.signs[1]! = 1
    rw [holo_signs_code119]
    decide
  · exact Or.inl rfl

theorem holo_row_code119_index002 :
    HoloNaturalRow directData (119 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 119 2 1517 (sortPair 28 47) 1
  · change directData.holoMaps[119]!.pairNumbers[2]! = 1517
    rw [holo_numbers_code119]
    decide
  · exact row_decode_of_list_query directData 1517 (sortPair 28 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 28 47) 6 6 1 1 119
      masks028 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[119]!.signs[2]! = 1
    rw [holo_signs_code119]
    decide
  · exact Or.inl rfl

theorem holo_row_code119_index003 :
    HoloNaturalRow directData (119 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 119 3 1484 (sortPair 27 53) (-1)
  · change directData.holoMaps[119]!.pairNumbers[3]! = 1484
    rw [holo_numbers_code119]
    decide
  · exact row_decode_of_list_query directData 1484 (sortPair 27 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 27 53) 6 2 1 5 119
      masks027 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[119]!.signs[3]! = (-1)
    rw [holo_signs_code119]
    decide
  · exact Or.inr rfl

theorem holo_row_code119_index004 :
    HoloNaturalRow directData (119 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 119 4 1559 (sortPair 29 51) (-1)
  · change directData.holoMaps[119]!.pairNumbers[4]! = 1559
    rw [holo_numbers_code119]
    decide
  · exact row_decode_of_list_query directData 1559 (sortPair 29 51) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 29 51) 2 6 5 1 119
      masks029 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[119]!.signs[4]! = (-1)
    rw [holo_signs_code119]
    decide
  · exact Or.inr rfl

theorem holo_row_code119_index005 :
    HoloNaturalRow directData (119 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 119 5 1232 (sortPair 21 56) (-1)
  · change directData.holoMaps[119]!.pairNumbers[5]! = 1232
    rw [holo_numbers_code119]
    decide
  · exact row_decode_of_list_query directData 1232 (sortPair 21 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 21 56) 6 4 1 3 119
      masks021 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[119]!.signs[5]! = (-1)
    rw [holo_signs_code119]
    decide
  · exact Or.inr rfl

theorem holo_row_code119_index006 :
    HoloNaturalRow directData (119 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 119 6 1769 (sortPair 35 54) (-1)
  · change directData.holoMaps[119]!.pairNumbers[6]! = 1769
    rw [holo_numbers_code119]
    decide
  · exact row_decode_of_list_query directData 1769 (sortPair 35 54) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 35 54) 4 6 3 1 119
      masks035 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[119]!.signs[6]! = (-1)
    rw [holo_signs_code119]
    decide
  · exact Or.inr rfl

theorem holo_row_code119_index007 :
    HoloNaturalRow directData (119 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 119 7 1976 (sortPair 42 65) (-1)
  · change directData.holoMaps[119]!.pairNumbers[7]! = 1976
    rw [holo_numbers_code119]
    decide
  · exact row_decode_of_list_query directData 1976 (sortPair 42 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 42 65) 5 4 2 3 119
      masks042 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[119]!.signs[7]! = (-1)
    rw [holo_signs_code119]
    decide
  · exact Or.inr rfl

theorem holo_row_code119_index008 :
    HoloNaturalRow directData (119 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 119 8 2042 (sortPair 45 62) (-1)
  · change directData.holoMaps[119]!.pairNumbers[8]! = 2042
    rw [holo_numbers_code119]
    decide
  · exact row_decode_of_list_query directData 2042 (sortPair 45 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 45 62) 3 2 4 5 119
      masks045 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[119]!.signs[8]! = (-1)
    rw [holo_signs_code119]
    decide
  · exact Or.inr rfl

theorem holo_rows_code119 :
    ∀ i : Fin ((holoCoordinates directData).gram 119).dimension,
      HoloRowSound directData (119 : Fin 256) i := by
  apply holo_rows_of_natural directData 119 9 holo_dimension_code119
  intro j
  fin_cases j
  · exact holo_row_code119_index000
  · exact holo_row_code119_index001
  · exact holo_row_code119_index002
  · exact holo_row_code119_index003
  · exact holo_row_code119_index004
  · exact holo_row_code119_index005
  · exact holo_row_code119_index006
  · exact holo_row_code119_index007
  · exact holo_row_code119_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code119_index000 :
    MixedNaturalRow directData (119 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 119 0 591 (8,55) 1
  · change directData.mixedMaps[119]!.pairNumbers[0]! = 591
    rw [mixed_numbers_code119]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (8,55) 4 4 3 3 119
      masks008 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[119]!.signs[0]! = 1
    rw [mixed_signs_code119]
    decide
  · exact Or.inl rfl

theorem mixed_row_code119_index001 :
    MixedNaturalRow directData (119 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 119 1 1593 (23,52) 1
  · change directData.mixedMaps[119]!.pairNumbers[1]! = 1593
    rw [mixed_numbers_code119]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (23,52) 2 2 5 5 119
      masks023 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[119]!.signs[1]! = 1
    rw [mixed_signs_code119]
    decide
  · exact Or.inl rfl

theorem mixed_row_code119_index002 :
    MixedNaturalRow directData (119 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 119 2 1923 (28,47) 1
  · change directData.mixedMaps[119]!.pairNumbers[2]! = 1923
    rw [mixed_numbers_code119]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (28,47) 6 6 1 1 119
      masks028 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[119]!.signs[2]! = 1
    rw [mixed_signs_code119]
    decide
  · exact Or.inl rfl

theorem mixed_row_code119_index003 :
    MixedNaturalRow directData (119 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 119 3 1862 (27,53) (-1)
  · change directData.mixedMaps[119]!.pairNumbers[3]! = 1862
    rw [mixed_numbers_code119]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (27,53) 6 2 1 5 119
      masks027 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[119]!.signs[3]! = (-1)
    rw [mixed_signs_code119]
    decide
  · exact Or.inr rfl

theorem mixed_row_code119_index004 :
    MixedNaturalRow directData (119 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 119 4 1994 (29,51) (-1)
  · change directData.mixedMaps[119]!.pairNumbers[4]! = 1994
    rw [mixed_numbers_code119]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (29,51) 2 6 5 1 119
      masks029 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[119]!.signs[4]! = (-1)
    rw [mixed_signs_code119]
    decide
  · exact Or.inr rfl

theorem mixed_row_code119_index005 :
    MixedNaturalRow directData (119 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 119 5 1463 (21,56) (-1)
  · change directData.mixedMaps[119]!.pairNumbers[5]! = 1463
    rw [mixed_numbers_code119]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (21,56) 6 4 1 3 119
      masks021 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[119]!.signs[5]! = (-1)
    rw [mixed_signs_code119]
    decide
  · exact Or.inr rfl

theorem mixed_row_code119_index006 :
    MixedNaturalRow directData (119 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 119 6 2399 (35,54) (-1)
  · change directData.mixedMaps[119]!.pairNumbers[6]! = 2399
    rw [mixed_numbers_code119]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (35,54) 4 6 3 1 119
      masks035 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[119]!.signs[6]! = (-1)
    rw [mixed_signs_code119]
    decide
  · exact Or.inr rfl

theorem mixed_row_code119_index007 :
    MixedNaturalRow directData (119 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 119 7 3177 (47,28) 1
  · change directData.mixedMaps[119]!.pairNumbers[7]! = 3177
    rw [mixed_numbers_code119]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (47,28) 1 1 6 6 119
      masks047 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[119]!.signs[7]! = 1
    rw [mixed_signs_code119]
    decide
  · exact Or.inl rfl

theorem mixed_row_code119_index008 :
    MixedNaturalRow directData (119 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 119 8 3507 (52,23) 1
  · change directData.mixedMaps[119]!.pairNumbers[8]! = 3507
    rw [mixed_numbers_code119]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (52,23) 5 5 2 2 119
      masks052 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[119]!.signs[8]! = 1
    rw [mixed_signs_code119]
    decide
  · exact Or.inl rfl

theorem mixed_row_code119_index009 :
    MixedNaturalRow directData (119 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 119 9 3446 (51,29) (-1)
  · change directData.mixedMaps[119]!.pairNumbers[9]! = 3446
    rw [mixed_numbers_code119]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (51,29) 5 1 2 6 119
      masks051 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[119]!.signs[9]! = (-1)
    rw [mixed_signs_code119]
    decide
  · exact Or.inr rfl

theorem mixed_row_code119_index010 :
    MixedNaturalRow directData (119 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 119 10 3578 (53,27) (-1)
  · change directData.mixedMaps[119]!.pairNumbers[10]! = 3578
    rw [mixed_numbers_code119]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (53,27) 1 5 6 2 119
      masks053 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[119]!.signs[10]! = (-1)
    rw [mixed_signs_code119]
    decide
  · exact Or.inr rfl

theorem mixed_row_code119_index011 :
    MixedNaturalRow directData (119 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 119 11 3693 (55,8) 1
  · change directData.mixedMaps[119]!.pairNumbers[11]! = 3693
    rw [mixed_numbers_code119]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (55,8) 3 3 4 4 119
      masks055 masks008 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[119]!.signs[11]! = 1
    rw [mixed_signs_code119]
    decide
  · exact Or.inl rfl

theorem mixed_row_code119_index012 :
    MixedNaturalRow directData (119 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 119 12 3653 (54,35) (-1)
  · change directData.mixedMaps[119]!.pairNumbers[12]! = 3653
    rw [mixed_numbers_code119]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (54,35) 3 1 4 6 119
      masks054 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[119]!.signs[12]! = (-1)
    rw [mixed_signs_code119]
    decide
  · exact Or.inr rfl

theorem mixed_row_code119_index013 :
    MixedNaturalRow directData (119 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 119 13 3773 (56,21) (-1)
  · change directData.mixedMaps[119]!.pairNumbers[13]! = 3773
    rw [mixed_numbers_code119]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (56,21) 1 3 6 4 119
      masks056 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[119]!.signs[13]! = (-1)
    rw [mixed_signs_code119]
    decide
  · exact Or.inr rfl

theorem mixed_row_code119_index014 :
    MixedNaturalRow directData (119 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 119 14 2879 (42,65) (-1)
  · change directData.mixedMaps[119]!.pairNumbers[14]! = 2879
    rw [mixed_numbers_code119]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (42,65) 5 4 2 3 119
      masks042 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[119]!.signs[14]! = (-1)
    rw [mixed_signs_code119]
    decide
  · exact Or.inr rfl

theorem mixed_row_code119_index015 :
    MixedNaturalRow directData (119 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 119 15 3077 (45,62) (-1)
  · change directData.mixedMaps[119]!.pairNumbers[15]! = 3077
    rw [mixed_numbers_code119]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (45,62) 3 2 4 5 119
      masks045 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[119]!.signs[15]! = (-1)
    rw [mixed_signs_code119]
    decide
  · exact Or.inr rfl

theorem mixed_row_code119_index016 :
    MixedNaturalRow directData (119 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 119 16 4199 (62,45) (-1)
  · change directData.mixedMaps[119]!.pairNumbers[16]! = 4199
    rw [mixed_numbers_code119]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (62,45) 4 5 3 2 119
      masks062 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[119]!.signs[16]! = (-1)
    rw [mixed_signs_code119]
    decide
  · exact Or.inr rfl

theorem mixed_row_code119_index017 :
    MixedNaturalRow directData (119 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 119 17 4397 (65,42) (-1)
  · change directData.mixedMaps[119]!.pairNumbers[17]! = 4397
    rw [mixed_numbers_code119]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (65,42) 2 3 5 4 119
      masks065 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[119]!.signs[17]! = (-1)
    rw [mixed_signs_code119]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code119 :
    ∀ i : Fin ((mixedCoordinates directData).gram 119).dimension,
      MixedRowSound directData (119 : Fin 256) i := by
  apply mixed_rows_of_natural directData 119 18 mixed_dimension_code119
  intro j
  fin_cases j
  · exact mixed_row_code119_index000
  · exact mixed_row_code119_index001
  · exact mixed_row_code119_index002
  · exact mixed_row_code119_index003
  · exact mixed_row_code119_index004
  · exact mixed_row_code119_index005
  · exact mixed_row_code119_index006
  · exact mixed_row_code119_index007
  · exact mixed_row_code119_index008
  · exact mixed_row_code119_index009
  · exact mixed_row_code119_index010
  · exact mixed_row_code119_index011
  · exact mixed_row_code119_index012
  · exact mixed_row_code119_index013
  · exact mixed_row_code119_index014
  · exact mixed_row_code119_index015
  · exact mixed_row_code119_index016
  · exact mixed_row_code119_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data
