/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/RowsPart04
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/RowsPart04.holo_row_code052_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes048Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code052_index000 :
    HoloNaturalRow directData (52 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 52 0 324 (sortPair 4 66) 1
  · change directData.holoMaps[52]!.pairNumbers[0]! = 324
    rw [holo_numbers_code052]
    decide
  · exact row_decode_of_list_query directData 324 (sortPair 4 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 66) 4 0 0 3 52
      masks004 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[52]!.signs[0]! = 1
    rw [holo_signs_code052]
    decide
  · exact Or.inl rfl

theorem holo_row_code052_index001 :
    HoloNaturalRow directData (52 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 52 1 1606 (sortPair 30 61) 1
  · change directData.holoMaps[52]!.pairNumbers[1]! = 1606
    rw [holo_numbers_code052]
    decide
  · exact row_decode_of_list_query directData 1606 (sortPair 30 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 30 61) 0 2 4 1 52
      masks030 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[52]!.signs[1]! = 1
    rw [holo_signs_code052]
    decide
  · exact Or.inl rfl

theorem holo_row_code052_index002 :
    HoloNaturalRow directData (52 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 52 2 1740 (sortPair 34 57) 1
  · change directData.holoMaps[52]!.pairNumbers[2]! = 1740
    rw [holo_numbers_code052]
    decide
  · exact row_decode_of_list_query directData 1740 (sortPair 34 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 34 57) 4 2 0 1 52
      masks034 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[52]!.signs[2]! = 1
    rw [holo_signs_code052]
    decide
  · exact Or.inl rfl

theorem holo_row_code052_index003 :
    HoloNaturalRow directData (52 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 52 3 1778 (sortPair 35 63) 1
  · change directData.holoMaps[52]!.pairNumbers[3]! = 1778
    rw [holo_numbers_code052]
    decide
  · exact row_decode_of_list_query directData 1778 (sortPair 35 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 35 63) 4 6 0 5 52
      masks035 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[52]!.signs[3]! = 1
    rw [holo_signs_code052]
    decide
  · exact Or.inl rfl

theorem holo_row_code052_index004 :
    HoloNaturalRow directData (52 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 52 4 1808 (sortPair 36 62) 1
  · change directData.holoMaps[52]!.pairNumbers[4]! = 1808
    rw [holo_numbers_code052]
    decide
  · exact row_decode_of_list_query directData 1808 (sortPair 36 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 36 62) 0 6 4 5 52
      masks036 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[52]!.signs[4]! = 1
    rw [holo_signs_code052]
    decide
  · exact Or.inl rfl

theorem holo_row_code052_index005 :
    HoloNaturalRow directData (52 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 52 5 1495 (sortPair 27 64) (-1)
  · change directData.holoMaps[52]!.pairNumbers[5]! = 1495
    rw [holo_numbers_code052]
    decide
  · exact row_decode_of_list_query directData 1495 (sortPair 27 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 27 64) 6 2 2 1 52
      masks027 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[52]!.signs[5]! = (-1)
    rw [holo_signs_code052]
    decide
  · exact Or.inr rfl

theorem holo_row_code052_index006 :
    HoloNaturalRow directData (52 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 52 6 1195 (sortPair 20 65) (-1)
  · change directData.holoMaps[52]!.pairNumbers[6]! = 1195
    rw [holo_numbers_code052]
    decide
  · exact row_decode_of_list_query directData 1195 (sortPair 20 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 20 65) 6 0 2 3 52
      masks020 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[52]!.signs[6]! = (-1)
    rw [holo_signs_code052]
    decide
  · exact Or.inr rfl

theorem holo_row_code052_index007 :
    HoloNaturalRow directData (52 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 52 7 2052 (sortPair 46 51) (-1)
  · change directData.holoMaps[52]!.pairNumbers[7]! = 2052
    rw [holo_numbers_code052]
    decide
  · exact row_decode_of_list_query directData 2052 (sortPair 46 51) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 46 51) 1 2 5 1 52
      masks046 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[52]!.signs[7]! = (-1)
    rw [holo_signs_code052]
    decide
  · exact Or.inr rfl

theorem holo_row_code052_index008 :
    HoloNaturalRow directData (52 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 52 8 1942 (sortPair 41 56) (-1)
  · change directData.holoMaps[52]!.pairNumbers[8]! = 1942
    rw [holo_numbers_code052]
    decide
  · exact row_decode_of_list_query directData 1942 (sortPair 41 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 41 56) 5 0 1 3 52
      masks041 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[52]!.signs[8]! = (-1)
    rw [holo_signs_code052]
    decide
  · exact Or.inr rfl

theorem holo_rows_code052 :
    ∀ i : Fin ((holoCoordinates directData).gram 52).dimension,
      HoloRowSound directData (52 : Fin 256) i := by
  apply holo_rows_of_natural directData 52 9 holo_dimension_code052
  intro j
  fin_cases j
  · exact holo_row_code052_index000
  · exact holo_row_code052_index001
  · exact holo_row_code052_index002
  · exact holo_row_code052_index003
  · exact holo_row_code052_index004
  · exact holo_row_code052_index005
  · exact holo_row_code052_index006
  · exact holo_row_code052_index007
  · exact holo_row_code052_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code052_index000 :
    MixedNaturalRow directData (52 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 52 0 334 (4,66) 1
  · change directData.mixedMaps[52]!.pairNumbers[0]! = 334
    rw [mixed_numbers_code052]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (4,66) 4 0 0 3 52
      masks004 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[52]!.signs[0]! = 1
    rw [mixed_signs_code052]
    decide
  · exact Or.inl rfl

theorem mixed_row_code052_index001 :
    MixedNaturalRow directData (52 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 52 1 2071 (30,61) 1
  · change directData.mixedMaps[52]!.pairNumbers[1]! = 2071
    rw [mixed_numbers_code052]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (30,61) 0 2 4 1 52
      masks030 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[52]!.signs[1]! = 1
    rw [mixed_signs_code052]
    decide
  · exact Or.inl rfl

theorem mixed_row_code052_index002 :
    MixedNaturalRow directData (52 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 52 2 2335 (34,57) 1
  · change directData.mixedMaps[52]!.pairNumbers[2]! = 2335
    rw [mixed_numbers_code052]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (34,57) 4 2 0 1 52
      masks034 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[52]!.signs[2]! = 1
    rw [mixed_signs_code052]
    decide
  · exact Or.inl rfl

theorem mixed_row_code052_index003 :
    MixedNaturalRow directData (52 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 52 3 2408 (35,63) 1
  · change directData.mixedMaps[52]!.pairNumbers[3]! = 2408
    rw [mixed_numbers_code052]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (35,63) 4 6 0 5 52
      masks035 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[52]!.signs[3]! = 1
    rw [mixed_signs_code052]
    decide
  · exact Or.inl rfl

theorem mixed_row_code052_index004 :
    MixedNaturalRow directData (52 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 52 4 2474 (36,62) 1
  · change directData.mixedMaps[52]!.pairNumbers[4]! = 2474
    rw [mixed_numbers_code052]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (36,62) 0 6 4 5 52
      masks036 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[52]!.signs[4]! = 1
    rw [mixed_signs_code052]
    decide
  · exact Or.inl rfl

theorem mixed_row_code052_index005 :
    MixedNaturalRow directData (52 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 52 5 1873 (27,64) (-1)
  · change directData.mixedMaps[52]!.pairNumbers[5]! = 1873
    rw [mixed_numbers_code052]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (27,64) 6 2 2 1 52
      masks027 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[52]!.signs[5]! = (-1)
    rw [mixed_signs_code052]
    decide
  · exact Or.inr rfl

theorem mixed_row_code052_index006 :
    MixedNaturalRow directData (52 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 52 6 1405 (20,65) (-1)
  · change directData.mixedMaps[52]!.pairNumbers[6]! = 1405
    rw [mixed_numbers_code052]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (20,65) 6 0 2 3 52
      masks020 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[52]!.signs[6]! = (-1)
    rw [mixed_signs_code052]
    decide
  · exact Or.inr rfl

theorem mixed_row_code052_index007 :
    MixedNaturalRow directData (52 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 52 7 3853 (57,34) 1
  · change directData.mixedMaps[52]!.pairNumbers[7]! = 3853
    rw [mixed_numbers_code052]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (57,34) 0 1 4 2 52
      masks057 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[52]!.signs[7]! = 1
    rw [mixed_signs_code052]
    decide
  · exact Or.inl rfl

theorem mixed_row_code052_index008 :
    MixedNaturalRow directData (52 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 52 8 4117 (61,30) 1
  · change directData.mixedMaps[52]!.pairNumbers[8]! = 4117
    rw [mixed_numbers_code052]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (61,30) 4 1 0 2 52
      masks061 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[52]!.signs[8]! = 1
    rw [mixed_signs_code052]
    decide
  · exact Or.inl rfl

theorem mixed_row_code052_index009 :
    MixedNaturalRow directData (52 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 52 9 4190 (62,36) 1
  · change directData.mixedMaps[52]!.pairNumbers[9]! = 4190
    rw [mixed_numbers_code052]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (62,36) 4 5 0 6 52
      masks062 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[52]!.signs[9]! = 1
    rw [mixed_signs_code052]
    decide
  · exact Or.inl rfl

theorem mixed_row_code052_index010 :
    MixedNaturalRow directData (52 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 52 10 4256 (63,35) 1
  · change directData.mixedMaps[52]!.pairNumbers[10]! = 4256
    rw [mixed_numbers_code052]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (63,35) 0 5 4 6 52
      masks063 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[52]!.signs[10]! = 1
    rw [mixed_signs_code052]
    decide
  · exact Or.inl rfl

theorem mixed_row_code052_index011 :
    MixedNaturalRow directData (52 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 52 11 4426 (66,4) 1
  · change directData.mixedMaps[52]!.pairNumbers[11]! = 4426
    rw [mixed_numbers_code052]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (66,4) 0 3 4 0 52
      masks066 masks004 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[52]!.signs[11]! = 1
    rw [mixed_signs_code052]
    decide
  · exact Or.inl rfl

theorem mixed_row_code052_index012 :
    MixedNaturalRow directData (52 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 52 12 4375 (65,20) (-1)
  · change directData.mixedMaps[52]!.pairNumbers[12]! = 4375
    rw [mixed_numbers_code052]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (65,20) 2 3 6 0 52
      masks065 masks020 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[52]!.signs[12]! = (-1)
    rw [mixed_signs_code052]
    decide
  · exact Or.inr rfl

theorem mixed_row_code052_index013 :
    MixedNaturalRow directData (52 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 52 13 4315 (64,27) (-1)
  · change directData.mixedMaps[52]!.pairNumbers[13]! = 4315
    rw [mixed_numbers_code052]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (64,27) 2 1 6 2 52
      masks064 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[52]!.signs[13]! = (-1)
    rw [mixed_signs_code052]
    decide
  · exact Or.inr rfl

theorem mixed_row_code052_index014 :
    MixedNaturalRow directData (52 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 52 14 3463 (51,46) (-1)
  · change directData.mixedMaps[52]!.pairNumbers[14]! = 3463
    rw [mixed_numbers_code052]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (51,46) 5 1 1 2 52
      masks051 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[52]!.signs[14]! = (-1)
    rw [mixed_signs_code052]
    decide
  · exact Or.inr rfl

theorem mixed_row_code052_index015 :
    MixedNaturalRow directData (52 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 52 15 3793 (56,41) (-1)
  · change directData.mixedMaps[52]!.pairNumbers[15]! = 3793
    rw [mixed_numbers_code052]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (56,41) 1 3 5 0 52
      masks056 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[52]!.signs[15]! = (-1)
    rw [mixed_signs_code052]
    decide
  · exact Or.inr rfl

theorem mixed_row_code052_index016 :
    MixedNaturalRow directData (52 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 52 16 2803 (41,56) (-1)
  · change directData.mixedMaps[52]!.pairNumbers[16]! = 2803
    rw [mixed_numbers_code052]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (41,56) 5 0 1 3 52
      masks041 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[52]!.signs[16]! = (-1)
    rw [mixed_signs_code052]
    decide
  · exact Or.inr rfl

theorem mixed_row_code052_index017 :
    MixedNaturalRow directData (52 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 52 17 3133 (46,51) (-1)
  · change directData.mixedMaps[52]!.pairNumbers[17]! = 3133
    rw [mixed_numbers_code052]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (46,51) 1 2 5 1 52
      masks046 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[52]!.signs[17]! = (-1)
    rw [mixed_signs_code052]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code052 :
    ∀ i : Fin ((mixedCoordinates directData).gram 52).dimension,
      MixedRowSound directData (52 : Fin 256) i := by
  apply mixed_rows_of_natural directData 52 18 mixed_dimension_code052
  intro j
  fin_cases j
  · exact mixed_row_code052_index000
  · exact mixed_row_code052_index001
  · exact mixed_row_code052_index002
  · exact mixed_row_code052_index003
  · exact mixed_row_code052_index004
  · exact mixed_row_code052_index005
  · exact mixed_row_code052_index006
  · exact mixed_row_code052_index007
  · exact mixed_row_code052_index008
  · exact mixed_row_code052_index009
  · exact mixed_row_code052_index010
  · exact mixed_row_code052_index011
  · exact mixed_row_code052_index012
  · exact mixed_row_code052_index013
  · exact mixed_row_code052_index014
  · exact mixed_row_code052_index015
  · exact mixed_row_code052_index016
  · exact mixed_row_code052_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data
