/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/RowsPart05
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/RowsPart05.holo_row_code053_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes048Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code053_index000 :
    HoloNaturalRow directData (53 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 53 0 314 (sortPair 4 56) 1
  · change directData.holoMaps[53]!.pairNumbers[0]! = 314
    rw [holo_numbers_code053]
    decide
  · exact row_decode_of_list_query directData 314 (sortPair 4 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 56) 4 0 1 3 53
      masks004 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[53]!.signs[0]! = 1
    rw [holo_signs_code053]
    decide
  · exact Or.inl rfl

theorem holo_row_code053_index001 :
    HoloNaturalRow directData (53 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 53 1 1596 (sortPair 30 51) 1
  · change directData.holoMaps[53]!.pairNumbers[1]! = 1596
    rw [holo_numbers_code053]
    decide
  · exact row_decode_of_list_query directData 1596 (sortPair 30 51) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 30 51) 0 2 5 1 53
      masks030 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[53]!.signs[1]! = 1
    rw [holo_signs_code053]
    decide
  · exact Or.inl rfl

theorem holo_row_code053_index002 :
    HoloNaturalRow directData (53 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 53 2 1730 (sortPair 34 47) 1
  · change directData.holoMaps[53]!.pairNumbers[2]! = 1730
    rw [holo_numbers_code053]
    decide
  · exact row_decode_of_list_query directData 1730 (sortPair 34 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 34 47) 4 2 1 1 53
      masks034 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[53]!.signs[2]! = 1
    rw [holo_signs_code053]
    decide
  · exact Or.inl rfl

theorem holo_row_code053_index003 :
    HoloNaturalRow directData (53 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 53 3 1768 (sortPair 35 53) 1
  · change directData.holoMaps[53]!.pairNumbers[3]! = 1768
    rw [holo_numbers_code053]
    decide
  · exact row_decode_of_list_query directData 1768 (sortPair 35 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 35 53) 4 6 1 5 53
      masks035 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[53]!.signs[3]! = 1
    rw [holo_signs_code053]
    decide
  · exact Or.inl rfl

theorem holo_row_code053_index004 :
    HoloNaturalRow directData (53 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 53 4 1798 (sortPair 36 52) 1
  · change directData.holoMaps[53]!.pairNumbers[4]! = 1798
    rw [holo_numbers_code053]
    decide
  · exact row_decode_of_list_query directData 1798 (sortPair 36 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 36 52) 0 6 5 5 53
      masks036 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[53]!.signs[4]! = 1
    rw [holo_signs_code053]
    decide
  · exact Or.inl rfl

theorem holo_row_code053_index005 :
    HoloNaturalRow directData (53 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 53 5 1485 (sortPair 27 54) (-1)
  · change directData.holoMaps[53]!.pairNumbers[5]! = 1485
    rw [holo_numbers_code053]
    decide
  · exact row_decode_of_list_query directData 1485 (sortPair 27 54) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 27 54) 6 2 3 1 53
      masks027 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[53]!.signs[5]! = (-1)
    rw [holo_signs_code053]
    decide
  · exact Or.inr rfl

theorem holo_row_code053_index006 :
    HoloNaturalRow directData (53 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 53 6 1185 (sortPair 20 55) (-1)
  · change directData.holoMaps[53]!.pairNumbers[6]! = 1185
    rw [holo_numbers_code053]
    decide
  · exact row_decode_of_list_query directData 1185 (sortPair 20 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 20 55) 6 0 3 3 53
      masks020 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[53]!.signs[6]! = (-1)
    rw [holo_signs_code053]
    decide
  · exact Or.inr rfl

theorem holo_row_code053_index007 :
    HoloNaturalRow directData (53 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 53 7 1952 (sortPair 41 66) (-1)
  · change directData.holoMaps[53]!.pairNumbers[7]! = 1952
    rw [holo_numbers_code053]
    decide
  · exact row_decode_of_list_query directData 1952 (sortPair 41 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 41 66) 5 0 0 3 53
      masks041 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[53]!.signs[7]! = (-1)
    rw [holo_signs_code053]
    decide
  · exact Or.inr rfl

theorem holo_row_code053_index008 :
    HoloNaturalRow directData (53 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 53 8 2062 (sortPair 46 61) (-1)
  · change directData.holoMaps[53]!.pairNumbers[8]! = 2062
    rw [holo_numbers_code053]
    decide
  · exact row_decode_of_list_query directData 2062 (sortPair 46 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 46 61) 1 2 4 1 53
      masks046 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[53]!.signs[8]! = (-1)
    rw [holo_signs_code053]
    decide
  · exact Or.inr rfl

theorem holo_rows_code053 :
    ∀ i : Fin ((holoCoordinates directData).gram 53).dimension,
      HoloRowSound directData (53 : Fin 256) i := by
  apply holo_rows_of_natural directData 53 9 holo_dimension_code053
  intro j
  fin_cases j
  · exact holo_row_code053_index000
  · exact holo_row_code053_index001
  · exact holo_row_code053_index002
  · exact holo_row_code053_index003
  · exact holo_row_code053_index004
  · exact holo_row_code053_index005
  · exact holo_row_code053_index006
  · exact holo_row_code053_index007
  · exact holo_row_code053_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code053_index000 :
    MixedNaturalRow directData (53 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 53 0 324 (4,56) 1
  · change directData.mixedMaps[53]!.pairNumbers[0]! = 324
    rw [mixed_numbers_code053]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (4,56) 4 0 1 3 53
      masks004 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[53]!.signs[0]! = 1
    rw [mixed_signs_code053]
    decide
  · exact Or.inl rfl

theorem mixed_row_code053_index001 :
    MixedNaturalRow directData (53 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 53 1 2061 (30,51) 1
  · change directData.mixedMaps[53]!.pairNumbers[1]! = 2061
    rw [mixed_numbers_code053]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (30,51) 0 2 5 1 53
      masks030 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[53]!.signs[1]! = 1
    rw [mixed_signs_code053]
    decide
  · exact Or.inl rfl

theorem mixed_row_code053_index002 :
    MixedNaturalRow directData (53 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 53 2 2325 (34,47) 1
  · change directData.mixedMaps[53]!.pairNumbers[2]! = 2325
    rw [mixed_numbers_code053]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (34,47) 4 2 1 1 53
      masks034 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[53]!.signs[2]! = 1
    rw [mixed_signs_code053]
    decide
  · exact Or.inl rfl

theorem mixed_row_code053_index003 :
    MixedNaturalRow directData (53 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 53 3 2398 (35,53) 1
  · change directData.mixedMaps[53]!.pairNumbers[3]! = 2398
    rw [mixed_numbers_code053]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (35,53) 4 6 1 5 53
      masks035 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[53]!.signs[3]! = 1
    rw [mixed_signs_code053]
    decide
  · exact Or.inl rfl

theorem mixed_row_code053_index004 :
    MixedNaturalRow directData (53 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 53 4 2464 (36,52) 1
  · change directData.mixedMaps[53]!.pairNumbers[4]! = 2464
    rw [mixed_numbers_code053]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (36,52) 0 6 5 5 53
      masks036 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[53]!.signs[4]! = 1
    rw [mixed_signs_code053]
    decide
  · exact Or.inl rfl

theorem mixed_row_code053_index005 :
    MixedNaturalRow directData (53 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 53 5 1863 (27,54) (-1)
  · change directData.mixedMaps[53]!.pairNumbers[5]! = 1863
    rw [mixed_numbers_code053]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (27,54) 6 2 3 1 53
      masks027 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[53]!.signs[5]! = (-1)
    rw [mixed_signs_code053]
    decide
  · exact Or.inr rfl

theorem mixed_row_code053_index006 :
    MixedNaturalRow directData (53 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 53 6 1395 (20,55) (-1)
  · change directData.mixedMaps[53]!.pairNumbers[6]! = 1395
    rw [mixed_numbers_code053]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (20,55) 6 0 3 3 53
      masks020 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[53]!.signs[6]! = (-1)
    rw [mixed_signs_code053]
    decide
  · exact Or.inr rfl

theorem mixed_row_code053_index007 :
    MixedNaturalRow directData (53 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 53 7 3183 (47,34) 1
  · change directData.mixedMaps[53]!.pairNumbers[7]! = 3183
    rw [mixed_numbers_code053]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (47,34) 1 1 4 2 53
      masks047 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[53]!.signs[7]! = 1
    rw [mixed_signs_code053]
    decide
  · exact Or.inl rfl

theorem mixed_row_code053_index008 :
    MixedNaturalRow directData (53 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 53 8 3447 (51,30) 1
  · change directData.mixedMaps[53]!.pairNumbers[8]! = 3447
    rw [mixed_numbers_code053]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (51,30) 5 1 0 2 53
      masks051 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[53]!.signs[8]! = 1
    rw [mixed_signs_code053]
    decide
  · exact Or.inl rfl

theorem mixed_row_code053_index009 :
    MixedNaturalRow directData (53 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 53 9 3520 (52,36) 1
  · change directData.mixedMaps[53]!.pairNumbers[9]! = 3520
    rw [mixed_numbers_code053]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (52,36) 5 5 0 6 53
      masks052 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[53]!.signs[9]! = 1
    rw [mixed_signs_code053]
    decide
  · exact Or.inl rfl

theorem mixed_row_code053_index010 :
    MixedNaturalRow directData (53 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 53 10 3586 (53,35) 1
  · change directData.mixedMaps[53]!.pairNumbers[10]! = 3586
    rw [mixed_numbers_code053]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (53,35) 1 5 4 6 53
      masks053 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[53]!.signs[10]! = 1
    rw [mixed_signs_code053]
    decide
  · exact Or.inl rfl

theorem mixed_row_code053_index011 :
    MixedNaturalRow directData (53 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 53 11 3756 (56,4) 1
  · change directData.mixedMaps[53]!.pairNumbers[11]! = 3756
    rw [mixed_numbers_code053]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (56,4) 1 3 4 0 53
      masks056 masks004 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[53]!.signs[11]! = 1
    rw [mixed_signs_code053]
    decide
  · exact Or.inl rfl

theorem mixed_row_code053_index012 :
    MixedNaturalRow directData (53 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 53 12 3705 (55,20) (-1)
  · change directData.mixedMaps[53]!.pairNumbers[12]! = 3705
    rw [mixed_numbers_code053]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (55,20) 3 3 6 0 53
      masks055 masks020 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[53]!.signs[12]! = (-1)
    rw [mixed_signs_code053]
    decide
  · exact Or.inr rfl

theorem mixed_row_code053_index013 :
    MixedNaturalRow directData (53 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 53 13 3645 (54,27) (-1)
  · change directData.mixedMaps[53]!.pairNumbers[13]! = 3645
    rw [mixed_numbers_code053]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (54,27) 3 1 6 2 53
      masks054 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[53]!.signs[13]! = (-1)
    rw [mixed_signs_code053]
    decide
  · exact Or.inr rfl

theorem mixed_row_code053_index014 :
    MixedNaturalRow directData (53 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 53 14 2813 (41,66) (-1)
  · change directData.mixedMaps[53]!.pairNumbers[14]! = 2813
    rw [mixed_numbers_code053]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (41,66) 5 0 0 3 53
      masks041 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[53]!.signs[14]! = (-1)
    rw [mixed_signs_code053]
    decide
  · exact Or.inr rfl

theorem mixed_row_code053_index015 :
    MixedNaturalRow directData (53 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 53 15 3143 (46,61) (-1)
  · change directData.mixedMaps[53]!.pairNumbers[15]! = 3143
    rw [mixed_numbers_code053]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (46,61) 1 2 4 1 53
      masks046 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[53]!.signs[15]! = (-1)
    rw [mixed_signs_code053]
    decide
  · exact Or.inr rfl

theorem mixed_row_code053_index016 :
    MixedNaturalRow directData (53 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 53 16 4133 (61,46) (-1)
  · change directData.mixedMaps[53]!.pairNumbers[16]! = 4133
    rw [mixed_numbers_code053]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (61,46) 4 1 1 2 53
      masks061 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[53]!.signs[16]! = (-1)
    rw [mixed_signs_code053]
    decide
  · exact Or.inr rfl

theorem mixed_row_code053_index017 :
    MixedNaturalRow directData (53 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 53 17 4463 (66,41) (-1)
  · change directData.mixedMaps[53]!.pairNumbers[17]! = 4463
    rw [mixed_numbers_code053]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (66,41) 0 3 5 0 53
      masks066 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[53]!.signs[17]! = (-1)
    rw [mixed_signs_code053]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code053 :
    ∀ i : Fin ((mixedCoordinates directData).gram 53).dimension,
      MixedRowSound directData (53 : Fin 256) i := by
  apply mixed_rows_of_natural directData 53 18 mixed_dimension_code053
  intro j
  fin_cases j
  · exact mixed_row_code053_index000
  · exact mixed_row_code053_index001
  · exact mixed_row_code053_index002
  · exact mixed_row_code053_index003
  · exact mixed_row_code053_index004
  · exact mixed_row_code053_index005
  · exact mixed_row_code053_index006
  · exact mixed_row_code053_index007
  · exact mixed_row_code053_index008
  · exact mixed_row_code053_index009
  · exact mixed_row_code053_index010
  · exact mixed_row_code053_index011
  · exact mixed_row_code053_index012
  · exact mixed_row_code053_index013
  · exact mixed_row_code053_index014
  · exact mixed_row_code053_index015
  · exact mixed_row_code053_index016
  · exact mixed_row_code053_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data
