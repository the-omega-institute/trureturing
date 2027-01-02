/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/RowsPart07
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/RowsPart07.holo_row_code055_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes048Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code055_index000 :
    HoloNaturalRow directData (55 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 55 0 313 (sortPair 4 55) 1
  · change directData.holoMaps[55]!.pairNumbers[0]! = 313
    rw [holo_numbers_code055]
    decide
  · exact row_decode_of_list_query directData 313 (sortPair 4 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 55) 4 0 3 3 55
      masks004 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[55]!.signs[0]! = 1
    rw [holo_signs_code055]
    decide
  · exact Or.inl rfl

theorem holo_row_code055_index001 :
    HoloNaturalRow directData (55 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 55 1 1316 (sortPair 23 51) 1
  · change directData.holoMaps[55]!.pairNumbers[1]! = 1316
    rw [holo_numbers_code055]
    decide
  · exact row_decode_of_list_query directData 1316 (sortPair 23 51) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 23 51) 2 2 5 1 55
      masks023 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[55]!.signs[1]! = 1
    rw [holo_signs_code055]
    decide
  · exact Or.inl rfl

theorem holo_row_code055_index002 :
    HoloNaturalRow directData (55 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 55 2 1478 (sortPair 27 47) 1
  · change directData.holoMaps[55]!.pairNumbers[2]! = 1478
    rw [holo_numbers_code055]
    decide
  · exact row_decode_of_list_query directData 1478 (sortPair 27 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 27 47) 6 2 1 1 55
      masks027 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[55]!.signs[2]! = 1
    rw [holo_signs_code055]
    decide
  · exact Or.inl rfl

theorem holo_row_code055_index003 :
    HoloNaturalRow directData (55 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 55 3 1523 (sortPair 28 53) 1
  · change directData.holoMaps[55]!.pairNumbers[3]! = 1523
    rw [holo_numbers_code055]
    decide
  · exact row_decode_of_list_query directData 1523 (sortPair 28 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 28 53) 6 6 1 5 55
      masks028 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[55]!.signs[3]! = 1
    rw [holo_signs_code055]
    decide
  · exact Or.inl rfl

theorem holo_row_code055_index004 :
    HoloNaturalRow directData (55 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 55 4 1560 (sortPair 29 52) 1
  · change directData.holoMaps[55]!.pairNumbers[4]! = 1560
    rw [holo_numbers_code055]
    decide
  · exact row_decode_of_list_query directData 1560 (sortPair 29 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 29 52) 2 6 5 5 55
      masks029 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[55]!.signs[4]! = 1
    rw [holo_signs_code055]
    decide
  · exact Or.inl rfl

theorem holo_row_code055_index005 :
    HoloNaturalRow directData (55 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 55 5 1186 (sortPair 20 56) (-1)
  · change directData.holoMaps[55]!.pairNumbers[5]! = 1186
    rw [holo_numbers_code055]
    decide
  · exact row_decode_of_list_query directData 1186 (sortPair 20 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 20 56) 6 0 1 3 55
      masks020 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[55]!.signs[5]! = (-1)
    rw [holo_signs_code055]
    decide
  · exact Or.inr rfl

theorem holo_row_code055_index006 :
    HoloNaturalRow directData (55 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 55 6 1737 (sortPair 34 54) (-1)
  · change directData.holoMaps[55]!.pairNumbers[6]! = 1737
    rw [holo_numbers_code055]
    decide
  · exact row_decode_of_list_query directData 1737 (sortPair 34 54) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 34 54) 4 2 3 1 55
      masks034 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[55]!.signs[6]! = (-1)
    rw [holo_signs_code055]
    decide
  · exact Or.inr rfl

theorem holo_row_code055_index007 :
    HoloNaturalRow directData (55 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 55 7 1951 (sortPair 41 65) (-1)
  · change directData.holoMaps[55]!.pairNumbers[7]! = 1951
    rw [holo_numbers_code055]
    decide
  · exact row_decode_of_list_query directData 1951 (sortPair 41 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 41 65) 5 0 2 3 55
      masks041 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[55]!.signs[7]! = (-1)
    rw [holo_signs_code055]
    decide
  · exact Or.inr rfl

theorem holo_row_code055_index008 :
    HoloNaturalRow directData (55 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 55 8 2041 (sortPair 45 61) (-1)
  · change directData.holoMaps[55]!.pairNumbers[8]! = 2041
    rw [holo_numbers_code055]
    decide
  · exact row_decode_of_list_query directData 2041 (sortPair 45 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 45 61) 3 2 4 1 55
      masks045 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[55]!.signs[8]! = (-1)
    rw [holo_signs_code055]
    decide
  · exact Or.inr rfl

theorem holo_rows_code055 :
    ∀ i : Fin ((holoCoordinates directData).gram 55).dimension,
      HoloRowSound directData (55 : Fin 256) i := by
  apply holo_rows_of_natural directData 55 9 holo_dimension_code055
  intro j
  fin_cases j
  · exact holo_row_code055_index000
  · exact holo_row_code055_index001
  · exact holo_row_code055_index002
  · exact holo_row_code055_index003
  · exact holo_row_code055_index004
  · exact holo_row_code055_index005
  · exact holo_row_code055_index006
  · exact holo_row_code055_index007
  · exact holo_row_code055_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code055_index000 :
    MixedNaturalRow directData (55 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 55 0 323 (4,55) 1
  · change directData.mixedMaps[55]!.pairNumbers[0]! = 323
    rw [mixed_numbers_code055]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (4,55) 4 0 3 3 55
      masks004 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[55]!.signs[0]! = 1
    rw [mixed_signs_code055]
    decide
  · exact Or.inl rfl

theorem mixed_row_code055_index001 :
    MixedNaturalRow directData (55 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 55 1 1592 (23,51) 1
  · change directData.mixedMaps[55]!.pairNumbers[1]! = 1592
    rw [mixed_numbers_code055]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (23,51) 2 2 5 1 55
      masks023 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[55]!.signs[1]! = 1
    rw [mixed_signs_code055]
    decide
  · exact Or.inl rfl

theorem mixed_row_code055_index002 :
    MixedNaturalRow directData (55 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 55 2 1856 (27,47) 1
  · change directData.mixedMaps[55]!.pairNumbers[2]! = 1856
    rw [mixed_numbers_code055]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (27,47) 6 2 1 1 55
      masks027 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[55]!.signs[2]! = 1
    rw [mixed_signs_code055]
    decide
  · exact Or.inl rfl

theorem mixed_row_code055_index003 :
    MixedNaturalRow directData (55 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 55 3 1929 (28,53) 1
  · change directData.mixedMaps[55]!.pairNumbers[3]! = 1929
    rw [mixed_numbers_code055]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (28,53) 6 6 1 5 55
      masks028 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[55]!.signs[3]! = 1
    rw [mixed_signs_code055]
    decide
  · exact Or.inl rfl

theorem mixed_row_code055_index004 :
    MixedNaturalRow directData (55 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 55 4 1995 (29,52) 1
  · change directData.mixedMaps[55]!.pairNumbers[4]! = 1995
    rw [mixed_numbers_code055]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (29,52) 2 6 5 5 55
      masks029 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[55]!.signs[4]! = 1
    rw [mixed_signs_code055]
    decide
  · exact Or.inl rfl

theorem mixed_row_code055_index005 :
    MixedNaturalRow directData (55 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 55 5 1396 (20,56) (-1)
  · change directData.mixedMaps[55]!.pairNumbers[5]! = 1396
    rw [mixed_numbers_code055]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (20,56) 6 0 1 3 55
      masks020 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[55]!.signs[5]! = (-1)
    rw [mixed_signs_code055]
    decide
  · exact Or.inr rfl

theorem mixed_row_code055_index006 :
    MixedNaturalRow directData (55 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 55 6 2332 (34,54) (-1)
  · change directData.mixedMaps[55]!.pairNumbers[6]! = 2332
    rw [mixed_numbers_code055]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (34,54) 4 2 3 1 55
      masks034 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[55]!.signs[6]! = (-1)
    rw [mixed_signs_code055]
    decide
  · exact Or.inr rfl

theorem mixed_row_code055_index007 :
    MixedNaturalRow directData (55 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 55 7 3176 (47,27) 1
  · change directData.mixedMaps[55]!.pairNumbers[7]! = 3176
    rw [mixed_numbers_code055]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (47,27) 1 1 6 2 55
      masks047 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[55]!.signs[7]! = 1
    rw [mixed_signs_code055]
    decide
  · exact Or.inl rfl

theorem mixed_row_code055_index008 :
    MixedNaturalRow directData (55 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 55 8 3440 (51,23) 1
  · change directData.mixedMaps[55]!.pairNumbers[8]! = 3440
    rw [mixed_numbers_code055]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (51,23) 5 1 2 2 55
      masks051 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[55]!.signs[8]! = 1
    rw [mixed_signs_code055]
    decide
  · exact Or.inl rfl

theorem mixed_row_code055_index009 :
    MixedNaturalRow directData (55 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 55 9 3513 (52,29) 1
  · change directData.mixedMaps[55]!.pairNumbers[9]! = 3513
    rw [mixed_numbers_code055]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (52,29) 5 5 2 6 55
      masks052 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[55]!.signs[9]! = 1
    rw [mixed_signs_code055]
    decide
  · exact Or.inl rfl

theorem mixed_row_code055_index010 :
    MixedNaturalRow directData (55 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 55 10 3579 (53,28) 1
  · change directData.mixedMaps[55]!.pairNumbers[10]! = 3579
    rw [mixed_numbers_code055]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (53,28) 1 5 6 6 55
      masks053 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[55]!.signs[10]! = 1
    rw [mixed_signs_code055]
    decide
  · exact Or.inl rfl

theorem mixed_row_code055_index011 :
    MixedNaturalRow directData (55 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 55 11 3689 (55,4) 1
  · change directData.mixedMaps[55]!.pairNumbers[11]! = 3689
    rw [mixed_numbers_code055]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (55,4) 3 3 4 0 55
      masks055 masks004 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[55]!.signs[11]! = 1
    rw [mixed_signs_code055]
    decide
  · exact Or.inl rfl

theorem mixed_row_code055_index012 :
    MixedNaturalRow directData (55 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 55 12 3652 (54,34) (-1)
  · change directData.mixedMaps[55]!.pairNumbers[12]! = 3652
    rw [mixed_numbers_code055]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (54,34) 3 1 4 2 55
      masks054 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[55]!.signs[12]! = (-1)
    rw [mixed_signs_code055]
    decide
  · exact Or.inr rfl

theorem mixed_row_code055_index013 :
    MixedNaturalRow directData (55 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 55 13 3772 (56,20) (-1)
  · change directData.mixedMaps[55]!.pairNumbers[13]! = 3772
    rw [mixed_numbers_code055]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (56,20) 1 3 6 0 55
      masks056 masks020 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[55]!.signs[13]! = (-1)
    rw [mixed_signs_code055]
    decide
  · exact Or.inr rfl

theorem mixed_row_code055_index014 :
    MixedNaturalRow directData (55 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 55 14 2812 (41,65) (-1)
  · change directData.mixedMaps[55]!.pairNumbers[14]! = 2812
    rw [mixed_numbers_code055]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (41,65) 5 0 2 3 55
      masks041 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[55]!.signs[14]! = (-1)
    rw [mixed_signs_code055]
    decide
  · exact Or.inr rfl

theorem mixed_row_code055_index015 :
    MixedNaturalRow directData (55 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 55 15 3076 (45,61) (-1)
  · change directData.mixedMaps[55]!.pairNumbers[15]! = 3076
    rw [mixed_numbers_code055]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (45,61) 3 2 4 1 55
      masks045 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[55]!.signs[15]! = (-1)
    rw [mixed_signs_code055]
    decide
  · exact Or.inr rfl

theorem mixed_row_code055_index016 :
    MixedNaturalRow directData (55 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 55 16 4132 (61,45) (-1)
  · change directData.mixedMaps[55]!.pairNumbers[16]! = 4132
    rw [mixed_numbers_code055]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (61,45) 4 1 3 2 55
      masks061 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[55]!.signs[16]! = (-1)
    rw [mixed_signs_code055]
    decide
  · exact Or.inr rfl

theorem mixed_row_code055_index017 :
    MixedNaturalRow directData (55 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 55 17 4396 (65,41) (-1)
  · change directData.mixedMaps[55]!.pairNumbers[17]! = 4396
    rw [mixed_numbers_code055]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (65,41) 2 3 5 0 55
      masks065 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[55]!.signs[17]! = (-1)
    rw [mixed_signs_code055]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code055 :
    ∀ i : Fin ((mixedCoordinates directData).gram 55).dimension,
      MixedRowSound directData (55 : Fin 256) i := by
  apply mixed_rows_of_natural directData 55 18 mixed_dimension_code055
  intro j
  fin_cases j
  · exact mixed_row_code055_index000
  · exact mixed_row_code055_index001
  · exact mixed_row_code055_index002
  · exact mixed_row_code055_index003
  · exact mixed_row_code055_index004
  · exact mixed_row_code055_index005
  · exact mixed_row_code055_index006
  · exact mixed_row_code055_index007
  · exact mixed_row_code055_index008
  · exact mixed_row_code055_index009
  · exact mixed_row_code055_index010
  · exact mixed_row_code055_index011
  · exact mixed_row_code055_index012
  · exact mixed_row_code055_index013
  · exact mixed_row_code055_index014
  · exact mixed_row_code055_index015
  · exact mixed_row_code055_index016
  · exact mixed_row_code055_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data
