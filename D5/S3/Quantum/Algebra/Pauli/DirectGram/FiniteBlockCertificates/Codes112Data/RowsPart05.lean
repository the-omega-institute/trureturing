/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/RowsPart05
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/RowsPart05.holo_row_code117_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes112Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code117_index000 :
    HoloNaturalRow directData (117 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 117 0 556 (sortPair 8 56) 1
  · change directData.holoMaps[117]!.pairNumbers[0]! = 556
    rw [holo_numbers_code117]
    decide
  · exact row_decode_of_list_query directData 556 (sortPair 8 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 8 56) 4 4 1 3 117
      masks008 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[117]!.signs[0]! = 1
    rw [holo_signs_code117]
    decide
  · exact Or.inl rfl

theorem holo_row_code117_index001 :
    HoloNaturalRow directData (117 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 117 1 1597 (sortPair 30 52) 1
  · change directData.holoMaps[117]!.pairNumbers[1]! = 1597
    rw [holo_numbers_code117]
    decide
  · exact row_decode_of_list_query directData 1597 (sortPair 30 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 30 52) 0 2 5 5 117
      masks030 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[117]!.signs[1]! = 1
    rw [holo_signs_code117]
    decide
  · exact Or.inl rfl

theorem holo_row_code117_index002 :
    HoloNaturalRow directData (117 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 117 2 1762 (sortPair 35 47) 1
  · change directData.holoMaps[117]!.pairNumbers[2]! = 1762
    rw [holo_numbers_code117]
    decide
  · exact row_decode_of_list_query directData 1762 (sortPair 35 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 35 47) 4 6 1 1 117
      masks035 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[117]!.signs[2]! = 1
    rw [holo_signs_code117]
    decide
  · exact Or.inl rfl

theorem holo_row_code117_index003 :
    HoloNaturalRow directData (117 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 117 3 1736 (sortPair 34 53) (-1)
  · change directData.holoMaps[117]!.pairNumbers[3]! = 1736
    rw [holo_numbers_code117]
    decide
  · exact row_decode_of_list_query directData 1736 (sortPair 34 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 34 53) 4 2 1 5 117
      masks034 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[117]!.signs[3]! = (-1)
    rw [holo_signs_code117]
    decide
  · exact Or.inr rfl

theorem holo_row_code117_index004 :
    HoloNaturalRow directData (117 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 117 4 1797 (sortPair 36 51) (-1)
  · change directData.holoMaps[117]!.pairNumbers[4]! = 1797
    rw [holo_numbers_code117]
    decide
  · exact row_decode_of_list_query directData 1797 (sortPair 36 51) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 36 51) 0 6 5 1 117
      masks036 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[117]!.signs[4]! = (-1)
    rw [holo_signs_code117]
    decide
  · exact Or.inr rfl

theorem holo_row_code117_index005 :
    HoloNaturalRow directData (117 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 117 5 1524 (sortPair 28 54) (-1)
  · change directData.holoMaps[117]!.pairNumbers[5]! = 1524
    rw [holo_numbers_code117]
    decide
  · exact row_decode_of_list_query directData 1524 (sortPair 28 54) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 28 54) 6 6 3 1 117
      masks028 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[117]!.signs[5]! = (-1)
    rw [holo_signs_code117]
    decide
  · exact Or.inr rfl

theorem holo_row_code117_index006 :
    HoloNaturalRow directData (117 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 117 6 1231 (sortPair 21 55) (-1)
  · change directData.holoMaps[117]!.pairNumbers[6]! = 1231
    rw [holo_numbers_code117]
    decide
  · exact row_decode_of_list_query directData 1231 (sortPair 21 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 21 55) 6 4 3 3 117
      masks021 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[117]!.signs[6]! = (-1)
    rw [holo_signs_code117]
    decide
  · exact Or.inr rfl

theorem holo_row_code117_index007 :
    HoloNaturalRow directData (117 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 117 7 1977 (sortPair 42 66) (-1)
  · change directData.holoMaps[117]!.pairNumbers[7]! = 1977
    rw [holo_numbers_code117]
    decide
  · exact row_decode_of_list_query directData 1977 (sortPair 42 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 42 66) 5 4 0 3 117
      masks042 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[117]!.signs[7]! = (-1)
    rw [holo_signs_code117]
    decide
  · exact Or.inr rfl

theorem holo_row_code117_index008 :
    HoloNaturalRow directData (117 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 117 8 2063 (sortPair 46 62) (-1)
  · change directData.holoMaps[117]!.pairNumbers[8]! = 2063
    rw [holo_numbers_code117]
    decide
  · exact row_decode_of_list_query directData 2063 (sortPair 46 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 46 62) 1 2 4 5 117
      masks046 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[117]!.signs[8]! = (-1)
    rw [holo_signs_code117]
    decide
  · exact Or.inr rfl

theorem holo_rows_code117 :
    ∀ i : Fin ((holoCoordinates directData).gram 117).dimension,
      HoloRowSound directData (117 : Fin 256) i := by
  apply holo_rows_of_natural directData 117 9 holo_dimension_code117
  intro j
  fin_cases j
  · exact holo_row_code117_index000
  · exact holo_row_code117_index001
  · exact holo_row_code117_index002
  · exact holo_row_code117_index003
  · exact holo_row_code117_index004
  · exact holo_row_code117_index005
  · exact holo_row_code117_index006
  · exact holo_row_code117_index007
  · exact holo_row_code117_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code117_index000 :
    MixedNaturalRow directData (117 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 117 0 592 (8,56) 1
  · change directData.mixedMaps[117]!.pairNumbers[0]! = 592
    rw [mixed_numbers_code117]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (8,56) 4 4 1 3 117
      masks008 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[117]!.signs[0]! = 1
    rw [mixed_signs_code117]
    decide
  · exact Or.inl rfl

theorem mixed_row_code117_index001 :
    MixedNaturalRow directData (117 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 117 1 2062 (30,52) 1
  · change directData.mixedMaps[117]!.pairNumbers[1]! = 2062
    rw [mixed_numbers_code117]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (30,52) 0 2 5 5 117
      masks030 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[117]!.signs[1]! = 1
    rw [mixed_signs_code117]
    decide
  · exact Or.inl rfl

theorem mixed_row_code117_index002 :
    MixedNaturalRow directData (117 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 117 2 2392 (35,47) 1
  · change directData.mixedMaps[117]!.pairNumbers[2]! = 2392
    rw [mixed_numbers_code117]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (35,47) 4 6 1 1 117
      masks035 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[117]!.signs[2]! = 1
    rw [mixed_signs_code117]
    decide
  · exact Or.inl rfl

theorem mixed_row_code117_index003 :
    MixedNaturalRow directData (117 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 117 3 2331 (34,53) (-1)
  · change directData.mixedMaps[117]!.pairNumbers[3]! = 2331
    rw [mixed_numbers_code117]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (34,53) 4 2 1 5 117
      masks034 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[117]!.signs[3]! = (-1)
    rw [mixed_signs_code117]
    decide
  · exact Or.inr rfl

theorem mixed_row_code117_index004 :
    MixedNaturalRow directData (117 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 117 4 2463 (36,51) (-1)
  · change directData.mixedMaps[117]!.pairNumbers[4]! = 2463
    rw [mixed_numbers_code117]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (36,51) 0 6 5 1 117
      masks036 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[117]!.signs[4]! = (-1)
    rw [mixed_signs_code117]
    decide
  · exact Or.inr rfl

theorem mixed_row_code117_index005 :
    MixedNaturalRow directData (117 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 117 5 1930 (28,54) (-1)
  · change directData.mixedMaps[117]!.pairNumbers[5]! = 1930
    rw [mixed_numbers_code117]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (28,54) 6 6 3 1 117
      masks028 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[117]!.signs[5]! = (-1)
    rw [mixed_signs_code117]
    decide
  · exact Or.inr rfl

theorem mixed_row_code117_index006 :
    MixedNaturalRow directData (117 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 117 6 1462 (21,55) (-1)
  · change directData.mixedMaps[117]!.pairNumbers[6]! = 1462
    rw [mixed_numbers_code117]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (21,55) 6 4 3 3 117
      masks021 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[117]!.signs[6]! = (-1)
    rw [mixed_signs_code117]
    decide
  · exact Or.inr rfl

theorem mixed_row_code117_index007 :
    MixedNaturalRow directData (117 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 117 7 3184 (47,35) 1
  · change directData.mixedMaps[117]!.pairNumbers[7]! = 3184
    rw [mixed_numbers_code117]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (47,35) 1 1 4 6 117
      masks047 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[117]!.signs[7]! = 1
    rw [mixed_signs_code117]
    decide
  · exact Or.inl rfl

theorem mixed_row_code117_index008 :
    MixedNaturalRow directData (117 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 117 8 3514 (52,30) 1
  · change directData.mixedMaps[117]!.pairNumbers[8]! = 3514
    rw [mixed_numbers_code117]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (52,30) 5 5 0 2 117
      masks052 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[117]!.signs[8]! = 1
    rw [mixed_signs_code117]
    decide
  · exact Or.inl rfl

theorem mixed_row_code117_index009 :
    MixedNaturalRow directData (117 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 117 9 3453 (51,36) (-1)
  · change directData.mixedMaps[117]!.pairNumbers[9]! = 3453
    rw [mixed_numbers_code117]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (51,36) 5 1 0 6 117
      masks051 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[117]!.signs[9]! = (-1)
    rw [mixed_signs_code117]
    decide
  · exact Or.inr rfl

theorem mixed_row_code117_index010 :
    MixedNaturalRow directData (117 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 117 10 3585 (53,34) (-1)
  · change directData.mixedMaps[117]!.pairNumbers[10]! = 3585
    rw [mixed_numbers_code117]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (53,34) 1 5 4 2 117
      masks053 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[117]!.signs[10]! = (-1)
    rw [mixed_signs_code117]
    decide
  · exact Or.inr rfl

theorem mixed_row_code117_index011 :
    MixedNaturalRow directData (117 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 117 11 3760 (56,8) 1
  · change directData.mixedMaps[117]!.pairNumbers[11]! = 3760
    rw [mixed_numbers_code117]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (56,8) 1 3 4 4 117
      masks056 masks008 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[117]!.signs[11]! = 1
    rw [mixed_signs_code117]
    decide
  · exact Or.inl rfl

theorem mixed_row_code117_index012 :
    MixedNaturalRow directData (117 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 117 12 3706 (55,21) (-1)
  · change directData.mixedMaps[117]!.pairNumbers[12]! = 3706
    rw [mixed_numbers_code117]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (55,21) 3 3 6 4 117
      masks055 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[117]!.signs[12]! = (-1)
    rw [mixed_signs_code117]
    decide
  · exact Or.inr rfl

theorem mixed_row_code117_index013 :
    MixedNaturalRow directData (117 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 117 13 3646 (54,28) (-1)
  · change directData.mixedMaps[117]!.pairNumbers[13]! = 3646
    rw [mixed_numbers_code117]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (54,28) 3 1 6 6 117
      masks054 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[117]!.signs[13]! = (-1)
    rw [mixed_signs_code117]
    decide
  · exact Or.inr rfl

theorem mixed_row_code117_index014 :
    MixedNaturalRow directData (117 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 117 14 2880 (42,66) (-1)
  · change directData.mixedMaps[117]!.pairNumbers[14]! = 2880
    rw [mixed_numbers_code117]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (42,66) 5 4 0 3 117
      masks042 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[117]!.signs[14]! = (-1)
    rw [mixed_signs_code117]
    decide
  · exact Or.inr rfl

theorem mixed_row_code117_index015 :
    MixedNaturalRow directData (117 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 117 15 3144 (46,62) (-1)
  · change directData.mixedMaps[117]!.pairNumbers[15]! = 3144
    rw [mixed_numbers_code117]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (46,62) 1 2 4 5 117
      masks046 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[117]!.signs[15]! = (-1)
    rw [mixed_signs_code117]
    decide
  · exact Or.inr rfl

theorem mixed_row_code117_index016 :
    MixedNaturalRow directData (117 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 117 16 4200 (62,46) (-1)
  · change directData.mixedMaps[117]!.pairNumbers[16]! = 4200
    rw [mixed_numbers_code117]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (62,46) 4 5 1 2 117
      masks062 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[117]!.signs[16]! = (-1)
    rw [mixed_signs_code117]
    decide
  · exact Or.inr rfl

theorem mixed_row_code117_index017 :
    MixedNaturalRow directData (117 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 117 17 4464 (66,42) (-1)
  · change directData.mixedMaps[117]!.pairNumbers[17]! = 4464
    rw [mixed_numbers_code117]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (66,42) 0 3 5 4 117
      masks066 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[117]!.signs[17]! = (-1)
    rw [mixed_signs_code117]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code117 :
    ∀ i : Fin ((mixedCoordinates directData).gram 117).dimension,
      MixedRowSound directData (117 : Fin 256) i := by
  apply mixed_rows_of_natural directData 117 18 mixed_dimension_code117
  intro j
  fin_cases j
  · exact mixed_row_code117_index000
  · exact mixed_row_code117_index001
  · exact mixed_row_code117_index002
  · exact mixed_row_code117_index003
  · exact mixed_row_code117_index004
  · exact mixed_row_code117_index005
  · exact mixed_row_code117_index006
  · exact mixed_row_code117_index007
  · exact mixed_row_code117_index008
  · exact mixed_row_code117_index009
  · exact mixed_row_code117_index010
  · exact mixed_row_code117_index011
  · exact mixed_row_code117_index012
  · exact mixed_row_code117_index013
  · exact mixed_row_code117_index014
  · exact mixed_row_code117_index015
  · exact mixed_row_code117_index016
  · exact mixed_row_code117_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data
