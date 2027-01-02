/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/RowsPart01
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/RowsPart01.holo_row_code097_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes096Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code097_index000 :
    HoloNaturalRow directData (97 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 97 0 772 (sortPair 12 46) 1
  · change directData.holoMaps[97]!.pairNumbers[0]! = 772
    rw [holo_numbers_code097]
    decide
  · exact row_decode_of_list_query directData 772 (sortPair 12 46) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 12 46) 0 4 1 2 97
      masks012 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[97]!.signs[0]! = 1
    rw [holo_signs_code097]
    decide
  · exact Or.inl rfl

theorem holo_row_code097_index001 :
    HoloNaturalRow directData (97 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 97 1 1588 (sortPair 30 43) 1
  · change directData.holoMaps[97]!.pairNumbers[1]! = 1588
    rw [holo_numbers_code097]
    decide
  · exact row_decode_of_list_query directData 1588 (sortPair 30 43) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 30 43) 0 2 1 4 97
      masks030 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[97]!.signs[1]! = 1
    rw [holo_signs_code097]
    decide
  · exact Or.inl rfl

theorem holo_row_code097_index002 :
    HoloNaturalRow directData (97 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 97 2 1783 (sortPair 36 37) 1
  · change directData.holoMaps[97]!.pairNumbers[2]! = 1783
    rw [holo_numbers_code097]
    decide
  · exact row_decode_of_list_query directData 1783 (sortPair 36 37) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 36 37) 0 6 1 0 97
      masks036 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[97]!.signs[2]! = 1
    rw [holo_signs_code097]
    decide
  · exact Or.inl rfl

theorem holo_row_code097_index003 :
    HoloNaturalRow directData (97 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 97 3 1756 (sortPair 35 41) (-1)
  · change directData.holoMaps[97]!.pairNumbers[3]! = 1756
    rw [holo_numbers_code097]
    decide
  · exact row_decode_of_list_query directData 1756 (sortPair 35 41) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 35 41) 4 6 5 0 97
      masks035 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[97]!.signs[3]! = (-1)
    rw [holo_signs_code097]
    decide
  · exact Or.inr rfl

theorem holo_row_code097_index004 :
    HoloNaturalRow directData (97 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 97 4 1725 (sortPair 34 42) (-1)
  · change directData.holoMaps[97]!.pairNumbers[4]! = 1725
    rw [holo_numbers_code097]
    decide
  · exact row_decode_of_list_query directData 1725 (sortPair 34 42) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 34 42) 4 2 5 4 97
      masks034 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[97]!.signs[4]! = (-1)
    rw [holo_signs_code097]
    decide
  · exact Or.inr rfl

theorem holo_row_code097_index005 :
    HoloNaturalRow directData (97 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 97 5 1552 (sortPair 29 44) (-1)
  · change directData.holoMaps[97]!.pairNumbers[5]! = 1552
    rw [holo_numbers_code097]
    decide
  · exact row_decode_of_list_query directData 1552 (sortPair 29 44) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 29 44) 2 6 3 0 97
      masks029 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[97]!.signs[5]! = (-1)
    rw [holo_signs_code097]
    decide
  · exact Or.inr rfl

theorem holo_row_code097_index006 :
    HoloNaturalRow directData (97 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 97 6 1266 (sortPair 22 45) (-1)
  · change directData.holoMaps[97]!.pairNumbers[6]! = 1266
    rw [holo_numbers_code097]
    decide
  · exact row_decode_of_list_query directData 1266 (sortPair 22 45) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 22 45) 2 4 3 2 97
      masks022 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[97]!.signs[6]! = (-1)
    rw [holo_signs_code097]
    decide
  · exact Or.inr rfl

theorem holo_row_code097_index007 :
    HoloNaturalRow directData (97 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 97 7 2186 (sortPair 53 66) 1
  · change directData.holoMaps[97]!.pairNumbers[7]! = 2186
    rw [holo_numbers_code097]
    decide
  · exact row_decode_of_list_query directData 2186 (sortPair 53 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 53 66) 1 5 0 3 97
      masks053 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[97]!.signs[7]! = 1
    rw [holo_signs_code097]
    decide
  · exact Or.inl rfl

theorem holo_row_code097_index008 :
    HoloNaturalRow directData (97 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 97 8 2219 (sortPair 56 63) 1
  · change directData.holoMaps[97]!.pairNumbers[8]! = 2219
    rw [holo_numbers_code097]
    decide
  · exact row_decode_of_list_query directData 2219 (sortPair 56 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 56 63) 1 3 0 5 97
      masks056 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[97]!.signs[8]! = 1
    rw [holo_signs_code097]
    decide
  · exact Or.inl rfl

theorem holo_rows_code097 :
    ∀ i : Fin ((holoCoordinates directData).gram 97).dimension,
      HoloRowSound directData (97 : Fin 256) i := by
  apply holo_rows_of_natural directData 97 9 holo_dimension_code097
  intro j
  fin_cases j
  · exact holo_row_code097_index000
  · exact holo_row_code097_index001
  · exact holo_row_code097_index002
  · exact holo_row_code097_index003
  · exact holo_row_code097_index004
  · exact holo_row_code097_index005
  · exact holo_row_code097_index006
  · exact holo_row_code097_index007
  · exact holo_row_code097_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code097_index000 :
    MixedNaturalRow directData (97 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 97 0 850 (12,46) 1
  · change directData.mixedMaps[97]!.pairNumbers[0]! = 850
    rw [mixed_numbers_code097]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (12,46) 0 4 1 2 97
      masks012 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[97]!.signs[0]! = 1
    rw [mixed_signs_code097]
    decide
  · exact Or.inl rfl

theorem mixed_row_code097_index001 :
    MixedNaturalRow directData (97 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 97 1 2053 (30,43) 1
  · change directData.mixedMaps[97]!.pairNumbers[1]! = 2053
    rw [mixed_numbers_code097]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (30,43) 0 2 1 4 97
      masks030 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[97]!.signs[1]! = 1
    rw [mixed_signs_code097]
    decide
  · exact Or.inl rfl

theorem mixed_row_code097_index002 :
    MixedNaturalRow directData (97 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 97 2 2449 (36,37) 1
  · change directData.mixedMaps[97]!.pairNumbers[2]! = 2449
    rw [mixed_numbers_code097]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (36,37) 0 6 1 0 97
      masks036 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[97]!.signs[2]! = 1
    rw [mixed_signs_code097]
    decide
  · exact Or.inl rfl

theorem mixed_row_code097_index003 :
    MixedNaturalRow directData (97 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 97 3 2386 (35,41) (-1)
  · change directData.mixedMaps[97]!.pairNumbers[3]! = 2386
    rw [mixed_numbers_code097]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (35,41) 4 6 5 0 97
      masks035 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[97]!.signs[3]! = (-1)
    rw [mixed_signs_code097]
    decide
  · exact Or.inr rfl

theorem mixed_row_code097_index004 :
    MixedNaturalRow directData (97 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 97 4 2320 (34,42) (-1)
  · change directData.mixedMaps[97]!.pairNumbers[4]! = 2320
    rw [mixed_numbers_code097]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (34,42) 4 2 5 4 97
      masks034 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[97]!.signs[4]! = (-1)
    rw [mixed_signs_code097]
    decide
  · exact Or.inr rfl

theorem mixed_row_code097_index005 :
    MixedNaturalRow directData (97 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 97 5 1987 (29,44) (-1)
  · change directData.mixedMaps[97]!.pairNumbers[5]! = 1987
    rw [mixed_numbers_code097]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (29,44) 2 6 3 0 97
      masks029 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[97]!.signs[5]! = (-1)
    rw [mixed_signs_code097]
    decide
  · exact Or.inr rfl

theorem mixed_row_code097_index006 :
    MixedNaturalRow directData (97 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 97 6 1519 (22,45) (-1)
  · change directData.mixedMaps[97]!.pairNumbers[6]! = 1519
    rw [mixed_numbers_code097]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (22,45) 2 4 3 2 97
      masks022 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[97]!.signs[6]! = (-1)
    rw [mixed_signs_code097]
    decide
  · exact Or.inr rfl

theorem mixed_row_code097_index007 :
    MixedNaturalRow directData (97 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 97 7 2515 (37,36) 1
  · change directData.mixedMaps[97]!.pairNumbers[7]! = 2515
    rw [mixed_numbers_code097]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (37,36) 1 0 0 6 97
      masks037 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[97]!.signs[7]! = 1
    rw [mixed_signs_code097]
    decide
  · exact Or.inl rfl

theorem mixed_row_code097_index008 :
    MixedNaturalRow directData (97 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 97 8 2911 (43,30) 1
  · change directData.mixedMaps[97]!.pairNumbers[8]! = 2911
    rw [mixed_numbers_code097]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (43,30) 1 4 0 2 97
      masks043 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[97]!.signs[8]! = 1
    rw [mixed_signs_code097]
    decide
  · exact Or.inl rfl

theorem mixed_row_code097_index009 :
    MixedNaturalRow directData (97 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 97 9 2848 (42,34) (-1)
  · change directData.mixedMaps[97]!.pairNumbers[9]! = 2848
    rw [mixed_numbers_code097]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (42,34) 5 4 4 2 97
      masks042 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[97]!.signs[9]! = (-1)
    rw [mixed_signs_code097]
    decide
  · exact Or.inr rfl

theorem mixed_row_code097_index010 :
    MixedNaturalRow directData (97 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 97 10 2782 (41,35) (-1)
  · change directData.mixedMaps[97]!.pairNumbers[10]! = 2782
    rw [mixed_numbers_code097]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (41,35) 5 0 4 6 97
      masks041 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[97]!.signs[10]! = (-1)
    rw [mixed_signs_code097]
    decide
  · exact Or.inr rfl

theorem mixed_row_code097_index011 :
    MixedNaturalRow directData (97 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 97 11 3094 (46,12) 1
  · change directData.mixedMaps[97]!.pairNumbers[11]! = 3094
    rw [mixed_numbers_code097]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (46,12) 1 2 0 4 97
      masks046 masks012 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[97]!.signs[11]! = 1
    rw [mixed_signs_code097]
    decide
  · exact Or.inl rfl

theorem mixed_row_code097_index012 :
    MixedNaturalRow directData (97 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 97 12 3037 (45,22) (-1)
  · change directData.mixedMaps[97]!.pairNumbers[12]! = 3037
    rw [mixed_numbers_code097]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (45,22) 3 2 2 4 97
      masks045 masks022 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[97]!.signs[12]! = (-1)
    rw [mixed_signs_code097]
    decide
  · exact Or.inr rfl

theorem mixed_row_code097_index013 :
    MixedNaturalRow directData (97 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 97 13 2977 (44,29) (-1)
  · change directData.mixedMaps[97]!.pairNumbers[13]! = 2977
    rw [mixed_numbers_code097]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (44,29) 3 0 2 6 97
      masks044 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[97]!.signs[13]! = (-1)
    rw [mixed_signs_code097]
    decide
  · exact Or.inr rfl

theorem mixed_row_code097_index014 :
    MixedNaturalRow directData (97 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 97 14 3617 (53,66) 1
  · change directData.mixedMaps[97]!.pairNumbers[14]! = 3617
    rw [mixed_numbers_code097]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (53,66) 1 5 0 3 97
      masks053 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[97]!.signs[14]! = 1
    rw [mixed_signs_code097]
    decide
  · exact Or.inl rfl

theorem mixed_row_code097_index015 :
    MixedNaturalRow directData (97 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 97 15 3815 (56,63) 1
  · change directData.mixedMaps[97]!.pairNumbers[15]! = 3815
    rw [mixed_numbers_code097]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (56,63) 1 3 0 5 97
      masks056 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[97]!.signs[15]! = 1
    rw [mixed_signs_code097]
    decide
  · exact Or.inl rfl

theorem mixed_row_code097_index016 :
    MixedNaturalRow directData (97 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 97 16 4277 (63,56) 1
  · change directData.mixedMaps[97]!.pairNumbers[16]! = 4277
    rw [mixed_numbers_code097]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (63,56) 0 5 1 3 97
      masks063 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[97]!.signs[16]! = 1
    rw [mixed_signs_code097]
    decide
  · exact Or.inl rfl

theorem mixed_row_code097_index017 :
    MixedNaturalRow directData (97 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 97 17 4475 (66,53) 1
  · change directData.mixedMaps[97]!.pairNumbers[17]! = 4475
    rw [mixed_numbers_code097]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (66,53) 0 3 1 5 97
      masks066 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[97]!.signs[17]! = 1
    rw [mixed_signs_code097]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code097 :
    ∀ i : Fin ((mixedCoordinates directData).gram 97).dimension,
      MixedRowSound directData (97 : Fin 256) i := by
  apply mixed_rows_of_natural directData 97 18 mixed_dimension_code097
  intro j
  fin_cases j
  · exact mixed_row_code097_index000
  · exact mixed_row_code097_index001
  · exact mixed_row_code097_index002
  · exact mixed_row_code097_index003
  · exact mixed_row_code097_index004
  · exact mixed_row_code097_index005
  · exact mixed_row_code097_index006
  · exact mixed_row_code097_index007
  · exact mixed_row_code097_index008
  · exact mixed_row_code097_index009
  · exact mixed_row_code097_index010
  · exact mixed_row_code097_index011
  · exact mixed_row_code097_index012
  · exact mixed_row_code097_index013
  · exact mixed_row_code097_index014
  · exact mixed_row_code097_index015
  · exact mixed_row_code097_index016
  · exact mixed_row_code097_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data
