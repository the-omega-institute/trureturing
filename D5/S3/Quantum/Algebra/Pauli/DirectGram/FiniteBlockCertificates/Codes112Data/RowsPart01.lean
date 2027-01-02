/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/RowsPart01
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/RowsPart01.holo_row_code113_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes112Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code113_index000 :
    HoloNaturalRow directData (113 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 113 0 782 (sortPair 12 56) 1
  · change directData.holoMaps[113]!.pairNumbers[0]! = 782
    rw [holo_numbers_code113]
    decide
  · exact row_decode_of_list_query directData 782 (sortPair 12 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 12 56) 0 4 1 3 113
      masks012 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[113]!.signs[0]! = 1
    rw [holo_signs_code113]
    decide
  · exact Or.inl rfl

theorem holo_row_code113_index001 :
    HoloNaturalRow directData (113 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 113 1 1598 (sortPair 30 53) 1
  · change directData.holoMaps[113]!.pairNumbers[1]! = 1598
    rw [holo_numbers_code113]
    decide
  · exact row_decode_of_list_query directData 1598 (sortPair 30 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 30 53) 0 2 1 5 113
      masks030 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[113]!.signs[1]! = 1
    rw [holo_signs_code113]
    decide
  · exact Or.inl rfl

theorem holo_row_code113_index002 :
    HoloNaturalRow directData (113 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 113 2 1793 (sortPair 36 47) 1
  · change directData.holoMaps[113]!.pairNumbers[2]! = 1793
    rw [holo_numbers_code113]
    decide
  · exact row_decode_of_list_query directData 1793 (sortPair 36 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 36 47) 0 6 1 1 113
      masks036 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[113]!.signs[2]! = 1
    rw [holo_signs_code113]
    decide
  · exact Or.inl rfl

theorem holo_row_code113_index003 :
    HoloNaturalRow directData (113 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 113 3 1766 (sortPair 35 51) (-1)
  · change directData.holoMaps[113]!.pairNumbers[3]! = 1766
    rw [holo_numbers_code113]
    decide
  · exact row_decode_of_list_query directData 1766 (sortPair 35 51) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 35 51) 4 6 5 1 113
      masks035 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[113]!.signs[3]! = (-1)
    rw [holo_signs_code113]
    decide
  · exact Or.inr rfl

theorem holo_row_code113_index004 :
    HoloNaturalRow directData (113 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 113 4 1735 (sortPair 34 52) (-1)
  · change directData.holoMaps[113]!.pairNumbers[4]! = 1735
    rw [holo_numbers_code113]
    decide
  · exact row_decode_of_list_query directData 1735 (sortPair 34 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 34 52) 4 2 5 5 113
      masks034 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[113]!.signs[4]! = (-1)
    rw [holo_signs_code113]
    decide
  · exact Or.inr rfl

theorem holo_row_code113_index005 :
    HoloNaturalRow directData (113 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 113 5 1562 (sortPair 29 54) (-1)
  · change directData.holoMaps[113]!.pairNumbers[5]! = 1562
    rw [holo_numbers_code113]
    decide
  · exact row_decode_of_list_query directData 1562 (sortPair 29 54) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 29 54) 2 6 3 1 113
      masks029 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[113]!.signs[5]! = (-1)
    rw [holo_signs_code113]
    decide
  · exact Or.inr rfl

theorem holo_row_code113_index006 :
    HoloNaturalRow directData (113 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 113 6 1276 (sortPair 22 55) (-1)
  · change directData.holoMaps[113]!.pairNumbers[6]! = 1276
    rw [holo_numbers_code113]
    decide
  · exact row_decode_of_list_query directData 1276 (sortPair 22 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 22 55) 2 4 3 3 113
      masks022 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[113]!.signs[6]! = (-1)
    rw [holo_signs_code113]
    decide
  · exact Or.inr rfl

theorem holo_row_code113_index007 :
    HoloNaturalRow directData (113 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 113 7 2001 (sortPair 43 66) (-1)
  · change directData.holoMaps[113]!.pairNumbers[7]! = 2001
    rw [holo_numbers_code113]
    decide
  · exact row_decode_of_list_query directData 2001 (sortPair 43 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 43 66) 1 4 0 3 113
      masks043 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[113]!.signs[7]! = (-1)
    rw [holo_signs_code113]
    decide
  · exact Or.inr rfl

theorem holo_row_code113_index008 :
    HoloNaturalRow directData (113 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 113 8 2064 (sortPair 46 63) (-1)
  · change directData.holoMaps[113]!.pairNumbers[8]! = 2064
    rw [holo_numbers_code113]
    decide
  · exact row_decode_of_list_query directData 2064 (sortPair 46 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 46 63) 1 2 0 5 113
      masks046 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[113]!.signs[8]! = (-1)
    rw [holo_signs_code113]
    decide
  · exact Or.inr rfl

theorem holo_rows_code113 :
    ∀ i : Fin ((holoCoordinates directData).gram 113).dimension,
      HoloRowSound directData (113 : Fin 256) i := by
  apply holo_rows_of_natural directData 113 9 holo_dimension_code113
  intro j
  fin_cases j
  · exact holo_row_code113_index000
  · exact holo_row_code113_index001
  · exact holo_row_code113_index002
  · exact holo_row_code113_index003
  · exact holo_row_code113_index004
  · exact holo_row_code113_index005
  · exact holo_row_code113_index006
  · exact holo_row_code113_index007
  · exact holo_row_code113_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code113_index000 :
    MixedNaturalRow directData (113 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 113 0 860 (12,56) 1
  · change directData.mixedMaps[113]!.pairNumbers[0]! = 860
    rw [mixed_numbers_code113]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (12,56) 0 4 1 3 113
      masks012 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[113]!.signs[0]! = 1
    rw [mixed_signs_code113]
    decide
  · exact Or.inl rfl

theorem mixed_row_code113_index001 :
    MixedNaturalRow directData (113 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 113 1 2063 (30,53) 1
  · change directData.mixedMaps[113]!.pairNumbers[1]! = 2063
    rw [mixed_numbers_code113]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (30,53) 0 2 1 5 113
      masks030 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[113]!.signs[1]! = 1
    rw [mixed_signs_code113]
    decide
  · exact Or.inl rfl

theorem mixed_row_code113_index002 :
    MixedNaturalRow directData (113 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 113 2 2459 (36,47) 1
  · change directData.mixedMaps[113]!.pairNumbers[2]! = 2459
    rw [mixed_numbers_code113]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (36,47) 0 6 1 1 113
      masks036 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[113]!.signs[2]! = 1
    rw [mixed_signs_code113]
    decide
  · exact Or.inl rfl

theorem mixed_row_code113_index003 :
    MixedNaturalRow directData (113 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 113 3 2396 (35,51) (-1)
  · change directData.mixedMaps[113]!.pairNumbers[3]! = 2396
    rw [mixed_numbers_code113]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (35,51) 4 6 5 1 113
      masks035 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[113]!.signs[3]! = (-1)
    rw [mixed_signs_code113]
    decide
  · exact Or.inr rfl

theorem mixed_row_code113_index004 :
    MixedNaturalRow directData (113 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 113 4 2330 (34,52) (-1)
  · change directData.mixedMaps[113]!.pairNumbers[4]! = 2330
    rw [mixed_numbers_code113]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (34,52) 4 2 5 5 113
      masks034 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[113]!.signs[4]! = (-1)
    rw [mixed_signs_code113]
    decide
  · exact Or.inr rfl

theorem mixed_row_code113_index005 :
    MixedNaturalRow directData (113 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 113 5 1997 (29,54) (-1)
  · change directData.mixedMaps[113]!.pairNumbers[5]! = 1997
    rw [mixed_numbers_code113]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (29,54) 2 6 3 1 113
      masks029 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[113]!.signs[5]! = (-1)
    rw [mixed_signs_code113]
    decide
  · exact Or.inr rfl

theorem mixed_row_code113_index006 :
    MixedNaturalRow directData (113 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 113 6 1529 (22,55) (-1)
  · change directData.mixedMaps[113]!.pairNumbers[6]! = 1529
    rw [mixed_numbers_code113]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (22,55) 2 4 3 3 113
      masks022 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[113]!.signs[6]! = (-1)
    rw [mixed_signs_code113]
    decide
  · exact Or.inr rfl

theorem mixed_row_code113_index007 :
    MixedNaturalRow directData (113 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 113 7 3185 (47,36) 1
  · change directData.mixedMaps[113]!.pairNumbers[7]! = 3185
    rw [mixed_numbers_code113]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (47,36) 1 1 0 6 113
      masks047 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[113]!.signs[7]! = 1
    rw [mixed_signs_code113]
    decide
  · exact Or.inl rfl

theorem mixed_row_code113_index008 :
    MixedNaturalRow directData (113 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 113 8 3581 (53,30) 1
  · change directData.mixedMaps[113]!.pairNumbers[8]! = 3581
    rw [mixed_numbers_code113]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (53,30) 1 5 0 2 113
      masks053 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[113]!.signs[8]! = 1
    rw [mixed_signs_code113]
    decide
  · exact Or.inl rfl

theorem mixed_row_code113_index009 :
    MixedNaturalRow directData (113 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 113 9 3518 (52,34) (-1)
  · change directData.mixedMaps[113]!.pairNumbers[9]! = 3518
    rw [mixed_numbers_code113]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (52,34) 5 5 4 2 113
      masks052 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[113]!.signs[9]! = (-1)
    rw [mixed_signs_code113]
    decide
  · exact Or.inr rfl

theorem mixed_row_code113_index010 :
    MixedNaturalRow directData (113 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 113 10 3452 (51,35) (-1)
  · change directData.mixedMaps[113]!.pairNumbers[10]! = 3452
    rw [mixed_numbers_code113]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (51,35) 5 1 4 6 113
      masks051 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[113]!.signs[10]! = (-1)
    rw [mixed_signs_code113]
    decide
  · exact Or.inr rfl

theorem mixed_row_code113_index011 :
    MixedNaturalRow directData (113 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 113 11 3764 (56,12) 1
  · change directData.mixedMaps[113]!.pairNumbers[11]! = 3764
    rw [mixed_numbers_code113]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (56,12) 1 3 0 4 113
      masks056 masks012 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[113]!.signs[11]! = 1
    rw [mixed_signs_code113]
    decide
  · exact Or.inl rfl

theorem mixed_row_code113_index012 :
    MixedNaturalRow directData (113 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 113 12 3707 (55,22) (-1)
  · change directData.mixedMaps[113]!.pairNumbers[12]! = 3707
    rw [mixed_numbers_code113]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (55,22) 3 3 2 4 113
      masks055 masks022 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[113]!.signs[12]! = (-1)
    rw [mixed_signs_code113]
    decide
  · exact Or.inr rfl

theorem mixed_row_code113_index013 :
    MixedNaturalRow directData (113 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 113 13 3647 (54,29) (-1)
  · change directData.mixedMaps[113]!.pairNumbers[13]! = 3647
    rw [mixed_numbers_code113]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (54,29) 3 1 2 6 113
      masks054 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[113]!.signs[13]! = (-1)
    rw [mixed_signs_code113]
    decide
  · exact Or.inr rfl

theorem mixed_row_code113_index014 :
    MixedNaturalRow directData (113 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 113 14 2947 (43,66) (-1)
  · change directData.mixedMaps[113]!.pairNumbers[14]! = 2947
    rw [mixed_numbers_code113]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (43,66) 1 4 0 3 113
      masks043 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[113]!.signs[14]! = (-1)
    rw [mixed_signs_code113]
    decide
  · exact Or.inr rfl

theorem mixed_row_code113_index015 :
    MixedNaturalRow directData (113 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 113 15 3145 (46,63) (-1)
  · change directData.mixedMaps[113]!.pairNumbers[15]! = 3145
    rw [mixed_numbers_code113]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (46,63) 1 2 0 5 113
      masks046 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[113]!.signs[15]! = (-1)
    rw [mixed_signs_code113]
    decide
  · exact Or.inr rfl

theorem mixed_row_code113_index016 :
    MixedNaturalRow directData (113 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 113 16 4267 (63,46) (-1)
  · change directData.mixedMaps[113]!.pairNumbers[16]! = 4267
    rw [mixed_numbers_code113]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (63,46) 0 5 1 2 113
      masks063 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[113]!.signs[16]! = (-1)
    rw [mixed_signs_code113]
    decide
  · exact Or.inr rfl

theorem mixed_row_code113_index017 :
    MixedNaturalRow directData (113 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 113 17 4465 (66,43) (-1)
  · change directData.mixedMaps[113]!.pairNumbers[17]! = 4465
    rw [mixed_numbers_code113]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (66,43) 0 3 1 4 113
      masks066 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[113]!.signs[17]! = (-1)
    rw [mixed_signs_code113]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code113 :
    ∀ i : Fin ((mixedCoordinates directData).gram 113).dimension,
      MixedRowSound directData (113 : Fin 256) i := by
  apply mixed_rows_of_natural directData 113 18 mixed_dimension_code113
  intro j
  fin_cases j
  · exact mixed_row_code113_index000
  · exact mixed_row_code113_index001
  · exact mixed_row_code113_index002
  · exact mixed_row_code113_index003
  · exact mixed_row_code113_index004
  · exact mixed_row_code113_index005
  · exact mixed_row_code113_index006
  · exact mixed_row_code113_index007
  · exact mixed_row_code113_index008
  · exact mixed_row_code113_index009
  · exact mixed_row_code113_index010
  · exact mixed_row_code113_index011
  · exact mixed_row_code113_index012
  · exact mixed_row_code113_index013
  · exact mixed_row_code113_index014
  · exact mixed_row_code113_index015
  · exact mixed_row_code113_index016
  · exact mixed_row_code113_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data
