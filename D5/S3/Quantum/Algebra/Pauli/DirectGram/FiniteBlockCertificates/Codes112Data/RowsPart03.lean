/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/RowsPart03
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/RowsPart03.holo_row_code115_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes112Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code115_index000 :
    HoloNaturalRow directData (115 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 115 0 781 (sortPair 12 55) 1
  · change directData.holoMaps[115]!.pairNumbers[0]! = 781
    rw [holo_numbers_code115]
    decide
  · exact row_decode_of_list_query directData 781 (sortPair 12 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 12 55) 0 4 3 3 115
      masks012 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[115]!.signs[0]! = 1
    rw [holo_signs_code115]
    decide
  · exact Or.inl rfl

theorem holo_row_code115_index001 :
    HoloNaturalRow directData (115 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 115 1 1318 (sortPair 23 53) 1
  · change directData.holoMaps[115]!.pairNumbers[1]! = 1318
    rw [holo_numbers_code115]
    decide
  · exact row_decode_of_list_query directData 1318 (sortPair 23 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 23 53) 2 2 1 5 115
      masks023 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[115]!.signs[1]! = 1
    rw [holo_signs_code115]
    decide
  · exact Or.inl rfl

theorem holo_row_code115_index002 :
    HoloNaturalRow directData (115 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 115 2 1555 (sortPair 29 47) 1
  · change directData.holoMaps[115]!.pairNumbers[2]! = 1555
    rw [holo_numbers_code115]
    decide
  · exact row_decode_of_list_query directData 1555 (sortPair 29 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 29 47) 2 6 1 1 115
      masks029 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[115]!.signs[2]! = 1
    rw [holo_signs_code115]
    decide
  · exact Or.inl rfl

theorem holo_row_code115_index003 :
    HoloNaturalRow directData (115 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 115 3 1521 (sortPair 28 51) (-1)
  · change directData.holoMaps[115]!.pairNumbers[3]! = 1521
    rw [holo_numbers_code115]
    decide
  · exact row_decode_of_list_query directData 1521 (sortPair 28 51) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 28 51) 6 6 5 1 115
      masks028 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[115]!.signs[3]! = (-1)
    rw [holo_signs_code115]
    decide
  · exact Or.inr rfl

theorem holo_row_code115_index004 :
    HoloNaturalRow directData (115 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 115 4 1483 (sortPair 27 52) (-1)
  · change directData.holoMaps[115]!.pairNumbers[4]! = 1483
    rw [holo_numbers_code115]
    decide
  · exact row_decode_of_list_query directData 1483 (sortPair 27 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 27 52) 6 2 5 5 115
      masks027 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[115]!.signs[4]! = (-1)
    rw [holo_signs_code115]
    decide
  · exact Or.inr rfl

theorem holo_row_code115_index005 :
    HoloNaturalRow directData (115 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 115 5 1277 (sortPair 22 56) (-1)
  · change directData.holoMaps[115]!.pairNumbers[5]! = 1277
    rw [holo_numbers_code115]
    decide
  · exact row_decode_of_list_query directData 1277 (sortPair 22 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 22 56) 2 4 1 3 115
      masks022 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[115]!.signs[5]! = (-1)
    rw [holo_signs_code115]
    decide
  · exact Or.inr rfl

theorem holo_row_code115_index006 :
    HoloNaturalRow directData (115 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 115 6 1800 (sortPair 36 54) (-1)
  · change directData.holoMaps[115]!.pairNumbers[6]! = 1800
    rw [holo_numbers_code115]
    decide
  · exact row_decode_of_list_query directData 1800 (sortPair 36 54) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 36 54) 0 6 3 1 115
      masks036 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[115]!.signs[6]! = (-1)
    rw [holo_signs_code115]
    decide
  · exact Or.inr rfl

theorem holo_row_code115_index007 :
    HoloNaturalRow directData (115 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 115 7 2000 (sortPair 43 65) (-1)
  · change directData.holoMaps[115]!.pairNumbers[7]! = 2000
    rw [holo_numbers_code115]
    decide
  · exact row_decode_of_list_query directData 2000 (sortPair 43 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 43 65) 1 4 2 3 115
      masks043 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[115]!.signs[7]! = (-1)
    rw [holo_signs_code115]
    decide
  · exact Or.inr rfl

theorem holo_row_code115_index008 :
    HoloNaturalRow directData (115 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 115 8 2043 (sortPair 45 63) (-1)
  · change directData.holoMaps[115]!.pairNumbers[8]! = 2043
    rw [holo_numbers_code115]
    decide
  · exact row_decode_of_list_query directData 2043 (sortPair 45 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 45 63) 3 2 0 5 115
      masks045 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[115]!.signs[8]! = (-1)
    rw [holo_signs_code115]
    decide
  · exact Or.inr rfl

theorem holo_rows_code115 :
    ∀ i : Fin ((holoCoordinates directData).gram 115).dimension,
      HoloRowSound directData (115 : Fin 256) i := by
  apply holo_rows_of_natural directData 115 9 holo_dimension_code115
  intro j
  fin_cases j
  · exact holo_row_code115_index000
  · exact holo_row_code115_index001
  · exact holo_row_code115_index002
  · exact holo_row_code115_index003
  · exact holo_row_code115_index004
  · exact holo_row_code115_index005
  · exact holo_row_code115_index006
  · exact holo_row_code115_index007
  · exact holo_row_code115_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code115_index000 :
    MixedNaturalRow directData (115 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 115 0 859 (12,55) 1
  · change directData.mixedMaps[115]!.pairNumbers[0]! = 859
    rw [mixed_numbers_code115]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (12,55) 0 4 3 3 115
      masks012 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[115]!.signs[0]! = 1
    rw [mixed_signs_code115]
    decide
  · exact Or.inl rfl

theorem mixed_row_code115_index001 :
    MixedNaturalRow directData (115 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 115 1 1594 (23,53) 1
  · change directData.mixedMaps[115]!.pairNumbers[1]! = 1594
    rw [mixed_numbers_code115]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (23,53) 2 2 1 5 115
      masks023 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[115]!.signs[1]! = 1
    rw [mixed_signs_code115]
    decide
  · exact Or.inl rfl

theorem mixed_row_code115_index002 :
    MixedNaturalRow directData (115 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 115 2 1990 (29,47) 1
  · change directData.mixedMaps[115]!.pairNumbers[2]! = 1990
    rw [mixed_numbers_code115]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (29,47) 2 6 1 1 115
      masks029 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[115]!.signs[2]! = 1
    rw [mixed_signs_code115]
    decide
  · exact Or.inl rfl

theorem mixed_row_code115_index003 :
    MixedNaturalRow directData (115 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 115 3 1927 (28,51) (-1)
  · change directData.mixedMaps[115]!.pairNumbers[3]! = 1927
    rw [mixed_numbers_code115]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (28,51) 6 6 5 1 115
      masks028 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[115]!.signs[3]! = (-1)
    rw [mixed_signs_code115]
    decide
  · exact Or.inr rfl

theorem mixed_row_code115_index004 :
    MixedNaturalRow directData (115 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 115 4 1861 (27,52) (-1)
  · change directData.mixedMaps[115]!.pairNumbers[4]! = 1861
    rw [mixed_numbers_code115]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (27,52) 6 2 5 5 115
      masks027 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[115]!.signs[4]! = (-1)
    rw [mixed_signs_code115]
    decide
  · exact Or.inr rfl

theorem mixed_row_code115_index005 :
    MixedNaturalRow directData (115 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 115 5 1530 (22,56) (-1)
  · change directData.mixedMaps[115]!.pairNumbers[5]! = 1530
    rw [mixed_numbers_code115]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (22,56) 2 4 1 3 115
      masks022 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[115]!.signs[5]! = (-1)
    rw [mixed_signs_code115]
    decide
  · exact Or.inr rfl

theorem mixed_row_code115_index006 :
    MixedNaturalRow directData (115 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 115 6 2466 (36,54) (-1)
  · change directData.mixedMaps[115]!.pairNumbers[6]! = 2466
    rw [mixed_numbers_code115]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (36,54) 0 6 3 1 115
      masks036 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[115]!.signs[6]! = (-1)
    rw [mixed_signs_code115]
    decide
  · exact Or.inr rfl

theorem mixed_row_code115_index007 :
    MixedNaturalRow directData (115 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 115 7 3178 (47,29) 1
  · change directData.mixedMaps[115]!.pairNumbers[7]! = 3178
    rw [mixed_numbers_code115]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (47,29) 1 1 2 6 115
      masks047 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[115]!.signs[7]! = 1
    rw [mixed_signs_code115]
    decide
  · exact Or.inl rfl

theorem mixed_row_code115_index008 :
    MixedNaturalRow directData (115 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 115 8 3574 (53,23) 1
  · change directData.mixedMaps[115]!.pairNumbers[8]! = 3574
    rw [mixed_numbers_code115]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (53,23) 1 5 2 2 115
      masks053 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[115]!.signs[8]! = 1
    rw [mixed_signs_code115]
    decide
  · exact Or.inl rfl

theorem mixed_row_code115_index009 :
    MixedNaturalRow directData (115 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 115 9 3511 (52,27) (-1)
  · change directData.mixedMaps[115]!.pairNumbers[9]! = 3511
    rw [mixed_numbers_code115]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (52,27) 5 5 6 2 115
      masks052 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[115]!.signs[9]! = (-1)
    rw [mixed_signs_code115]
    decide
  · exact Or.inr rfl

theorem mixed_row_code115_index010 :
    MixedNaturalRow directData (115 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 115 10 3445 (51,28) (-1)
  · change directData.mixedMaps[115]!.pairNumbers[10]! = 3445
    rw [mixed_numbers_code115]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (51,28) 5 1 6 6 115
      masks051 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[115]!.signs[10]! = (-1)
    rw [mixed_signs_code115]
    decide
  · exact Or.inr rfl

theorem mixed_row_code115_index011 :
    MixedNaturalRow directData (115 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 115 11 3697 (55,12) 1
  · change directData.mixedMaps[115]!.pairNumbers[11]! = 3697
    rw [mixed_numbers_code115]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (55,12) 3 3 0 4 115
      masks055 masks012 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[115]!.signs[11]! = 1
    rw [mixed_signs_code115]
    decide
  · exact Or.inl rfl

theorem mixed_row_code115_index012 :
    MixedNaturalRow directData (115 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 115 12 3654 (54,36) (-1)
  · change directData.mixedMaps[115]!.pairNumbers[12]! = 3654
    rw [mixed_numbers_code115]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (54,36) 3 1 0 6 115
      masks054 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[115]!.signs[12]! = (-1)
    rw [mixed_signs_code115]
    decide
  · exact Or.inr rfl

theorem mixed_row_code115_index013 :
    MixedNaturalRow directData (115 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 115 13 3774 (56,22) (-1)
  · change directData.mixedMaps[115]!.pairNumbers[13]! = 3774
    rw [mixed_numbers_code115]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (56,22) 1 3 2 4 115
      masks056 masks022 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[115]!.signs[13]! = (-1)
    rw [mixed_signs_code115]
    decide
  · exact Or.inr rfl

theorem mixed_row_code115_index014 :
    MixedNaturalRow directData (115 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 115 14 2946 (43,65) (-1)
  · change directData.mixedMaps[115]!.pairNumbers[14]! = 2946
    rw [mixed_numbers_code115]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (43,65) 1 4 2 3 115
      masks043 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[115]!.signs[14]! = (-1)
    rw [mixed_signs_code115]
    decide
  · exact Or.inr rfl

theorem mixed_row_code115_index015 :
    MixedNaturalRow directData (115 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 115 15 3078 (45,63) (-1)
  · change directData.mixedMaps[115]!.pairNumbers[15]! = 3078
    rw [mixed_numbers_code115]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (45,63) 3 2 0 5 115
      masks045 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[115]!.signs[15]! = (-1)
    rw [mixed_signs_code115]
    decide
  · exact Or.inr rfl

theorem mixed_row_code115_index016 :
    MixedNaturalRow directData (115 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 115 16 4266 (63,45) (-1)
  · change directData.mixedMaps[115]!.pairNumbers[16]! = 4266
    rw [mixed_numbers_code115]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (63,45) 0 5 3 2 115
      masks063 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[115]!.signs[16]! = (-1)
    rw [mixed_signs_code115]
    decide
  · exact Or.inr rfl

theorem mixed_row_code115_index017 :
    MixedNaturalRow directData (115 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 115 17 4398 (65,43) (-1)
  · change directData.mixedMaps[115]!.pairNumbers[17]! = 4398
    rw [mixed_numbers_code115]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (65,43) 2 3 1 4 115
      masks065 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[115]!.signs[17]! = (-1)
    rw [mixed_signs_code115]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code115 :
    ∀ i : Fin ((mixedCoordinates directData).gram 115).dimension,
      MixedRowSound directData (115 : Fin 256) i := by
  apply mixed_rows_of_natural directData 115 18 mixed_dimension_code115
  intro j
  fin_cases j
  · exact mixed_row_code115_index000
  · exact mixed_row_code115_index001
  · exact mixed_row_code115_index002
  · exact mixed_row_code115_index003
  · exact mixed_row_code115_index004
  · exact mixed_row_code115_index005
  · exact mixed_row_code115_index006
  · exact mixed_row_code115_index007
  · exact mixed_row_code115_index008
  · exact mixed_row_code115_index009
  · exact mixed_row_code115_index010
  · exact mixed_row_code115_index011
  · exact mixed_row_code115_index012
  · exact mixed_row_code115_index013
  · exact mixed_row_code115_index014
  · exact mixed_row_code115_index015
  · exact mixed_row_code115_index016
  · exact mixed_row_code115_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data
