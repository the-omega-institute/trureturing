/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/RowsPart03
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/RowsPart03.holo_row_code099_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes096Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code099_index000 :
    HoloNaturalRow directData (99 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 99 0 771 (sortPair 12 45) 1
  · change directData.holoMaps[99]!.pairNumbers[0]! = 771
    rw [holo_numbers_code099]
    decide
  · exact row_decode_of_list_query directData 771 (sortPair 12 45) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 12 45) 0 4 3 2 99
      masks012 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[99]!.signs[0]! = 1
    rw [holo_signs_code099]
    decide
  · exact Or.inl rfl

theorem holo_row_code099_index001 :
    HoloNaturalRow directData (99 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 99 1 1308 (sortPair 23 43) 1
  · change directData.holoMaps[99]!.pairNumbers[1]! = 1308
    rw [holo_numbers_code099]
    decide
  · exact row_decode_of_list_query directData 1308 (sortPair 23 43) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 23 43) 2 2 1 4 99
      masks023 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[99]!.signs[1]! = 1
    rw [holo_signs_code099]
    decide
  · exact Or.inl rfl

theorem holo_row_code099_index002 :
    HoloNaturalRow directData (99 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 99 2 1545 (sortPair 29 37) 1
  · change directData.holoMaps[99]!.pairNumbers[2]! = 1545
    rw [holo_numbers_code099]
    decide
  · exact row_decode_of_list_query directData 1545 (sortPair 29 37) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 29 37) 2 6 1 0 99
      masks029 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[99]!.signs[2]! = 1
    rw [holo_signs_code099]
    decide
  · exact Or.inl rfl

theorem holo_row_code099_index003 :
    HoloNaturalRow directData (99 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 99 3 1511 (sortPair 28 41) (-1)
  · change directData.holoMaps[99]!.pairNumbers[3]! = 1511
    rw [holo_numbers_code099]
    decide
  · exact row_decode_of_list_query directData 1511 (sortPair 28 41) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 28 41) 6 6 5 0 99
      masks028 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[99]!.signs[3]! = (-1)
    rw [holo_signs_code099]
    decide
  · exact Or.inr rfl

theorem holo_row_code099_index004 :
    HoloNaturalRow directData (99 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 99 4 1473 (sortPair 27 42) (-1)
  · change directData.holoMaps[99]!.pairNumbers[4]! = 1473
    rw [holo_numbers_code099]
    decide
  · exact row_decode_of_list_query directData 1473 (sortPair 27 42) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 27 42) 6 2 5 4 99
      masks027 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[99]!.signs[4]! = (-1)
    rw [holo_signs_code099]
    decide
  · exact Or.inr rfl

theorem holo_row_code099_index005 :
    HoloNaturalRow directData (99 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 99 5 1267 (sortPair 22 46) (-1)
  · change directData.holoMaps[99]!.pairNumbers[5]! = 1267
    rw [holo_numbers_code099]
    decide
  · exact row_decode_of_list_query directData 1267 (sortPair 22 46) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 22 46) 2 4 1 2 99
      masks022 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[99]!.signs[5]! = (-1)
    rw [holo_signs_code099]
    decide
  · exact Or.inr rfl

theorem holo_row_code099_index006 :
    HoloNaturalRow directData (99 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 99 6 1790 (sortPair 36 44) (-1)
  · change directData.holoMaps[99]!.pairNumbers[6]! = 1790
    rw [holo_numbers_code099]
    decide
  · exact row_decode_of_list_query directData 1790 (sortPair 36 44) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 36 44) 0 6 3 0 99
      masks036 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[99]!.signs[6]! = (-1)
    rw [holo_signs_code099]
    decide
  · exact Or.inr rfl

theorem holo_row_code099_index007 :
    HoloNaturalRow directData (99 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 99 7 2185 (sortPair 53 65) 1
  · change directData.holoMaps[99]!.pairNumbers[7]! = 2185
    rw [holo_numbers_code099]
    decide
  · exact row_decode_of_list_query directData 2185 (sortPair 53 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 53 65) 1 5 2 3 99
      masks053 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[99]!.signs[7]! = 1
    rw [holo_signs_code099]
    decide
  · exact Or.inl rfl

theorem holo_row_code099_index008 :
    HoloNaturalRow directData (99 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 99 8 2208 (sortPair 55 63) 1
  · change directData.holoMaps[99]!.pairNumbers[8]! = 2208
    rw [holo_numbers_code099]
    decide
  · exact row_decode_of_list_query directData 2208 (sortPair 55 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 55 63) 3 3 0 5 99
      masks055 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[99]!.signs[8]! = 1
    rw [holo_signs_code099]
    decide
  · exact Or.inl rfl

theorem holo_rows_code099 :
    ∀ i : Fin ((holoCoordinates directData).gram 99).dimension,
      HoloRowSound directData (99 : Fin 256) i := by
  apply holo_rows_of_natural directData 99 9 holo_dimension_code099
  intro j
  fin_cases j
  · exact holo_row_code099_index000
  · exact holo_row_code099_index001
  · exact holo_row_code099_index002
  · exact holo_row_code099_index003
  · exact holo_row_code099_index004
  · exact holo_row_code099_index005
  · exact holo_row_code099_index006
  · exact holo_row_code099_index007
  · exact holo_row_code099_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code099_index000 :
    MixedNaturalRow directData (99 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 99 0 849 (12,45) 1
  · change directData.mixedMaps[99]!.pairNumbers[0]! = 849
    rw [mixed_numbers_code099]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (12,45) 0 4 3 2 99
      masks012 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[99]!.signs[0]! = 1
    rw [mixed_signs_code099]
    decide
  · exact Or.inl rfl

theorem mixed_row_code099_index001 :
    MixedNaturalRow directData (99 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 99 1 1584 (23,43) 1
  · change directData.mixedMaps[99]!.pairNumbers[1]! = 1584
    rw [mixed_numbers_code099]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (23,43) 2 2 1 4 99
      masks023 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[99]!.signs[1]! = 1
    rw [mixed_signs_code099]
    decide
  · exact Or.inl rfl

theorem mixed_row_code099_index002 :
    MixedNaturalRow directData (99 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 99 2 1980 (29,37) 1
  · change directData.mixedMaps[99]!.pairNumbers[2]! = 1980
    rw [mixed_numbers_code099]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (29,37) 2 6 1 0 99
      masks029 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[99]!.signs[2]! = 1
    rw [mixed_signs_code099]
    decide
  · exact Or.inl rfl

theorem mixed_row_code099_index003 :
    MixedNaturalRow directData (99 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 99 3 1917 (28,41) (-1)
  · change directData.mixedMaps[99]!.pairNumbers[3]! = 1917
    rw [mixed_numbers_code099]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (28,41) 6 6 5 0 99
      masks028 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[99]!.signs[3]! = (-1)
    rw [mixed_signs_code099]
    decide
  · exact Or.inr rfl

theorem mixed_row_code099_index004 :
    MixedNaturalRow directData (99 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 99 4 1851 (27,42) (-1)
  · change directData.mixedMaps[99]!.pairNumbers[4]! = 1851
    rw [mixed_numbers_code099]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (27,42) 6 2 5 4 99
      masks027 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[99]!.signs[4]! = (-1)
    rw [mixed_signs_code099]
    decide
  · exact Or.inr rfl

theorem mixed_row_code099_index005 :
    MixedNaturalRow directData (99 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 99 5 1520 (22,46) (-1)
  · change directData.mixedMaps[99]!.pairNumbers[5]! = 1520
    rw [mixed_numbers_code099]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (22,46) 2 4 1 2 99
      masks022 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[99]!.signs[5]! = (-1)
    rw [mixed_signs_code099]
    decide
  · exact Or.inr rfl

theorem mixed_row_code099_index006 :
    MixedNaturalRow directData (99 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 99 6 2456 (36,44) (-1)
  · change directData.mixedMaps[99]!.pairNumbers[6]! = 2456
    rw [mixed_numbers_code099]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (36,44) 0 6 3 0 99
      masks036 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[99]!.signs[6]! = (-1)
    rw [mixed_signs_code099]
    decide
  · exact Or.inr rfl

theorem mixed_row_code099_index007 :
    MixedNaturalRow directData (99 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 99 7 2508 (37,29) 1
  · change directData.mixedMaps[99]!.pairNumbers[7]! = 2508
    rw [mixed_numbers_code099]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (37,29) 1 0 2 6 99
      masks037 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[99]!.signs[7]! = 1
    rw [mixed_signs_code099]
    decide
  · exact Or.inl rfl

theorem mixed_row_code099_index008 :
    MixedNaturalRow directData (99 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 99 8 2904 (43,23) 1
  · change directData.mixedMaps[99]!.pairNumbers[8]! = 2904
    rw [mixed_numbers_code099]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (43,23) 1 4 2 2 99
      masks043 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[99]!.signs[8]! = 1
    rw [mixed_signs_code099]
    decide
  · exact Or.inl rfl

theorem mixed_row_code099_index009 :
    MixedNaturalRow directData (99 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 99 9 2841 (42,27) (-1)
  · change directData.mixedMaps[99]!.pairNumbers[9]! = 2841
    rw [mixed_numbers_code099]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (42,27) 5 4 6 2 99
      masks042 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[99]!.signs[9]! = (-1)
    rw [mixed_signs_code099]
    decide
  · exact Or.inr rfl

theorem mixed_row_code099_index010 :
    MixedNaturalRow directData (99 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 99 10 2775 (41,28) (-1)
  · change directData.mixedMaps[99]!.pairNumbers[10]! = 2775
    rw [mixed_numbers_code099]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (41,28) 5 0 6 6 99
      masks041 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[99]!.signs[10]! = (-1)
    rw [mixed_signs_code099]
    decide
  · exact Or.inr rfl

theorem mixed_row_code099_index011 :
    MixedNaturalRow directData (99 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 99 11 3027 (45,12) 1
  · change directData.mixedMaps[99]!.pairNumbers[11]! = 3027
    rw [mixed_numbers_code099]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (45,12) 3 2 0 4 99
      masks045 masks012 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[99]!.signs[11]! = 1
    rw [mixed_signs_code099]
    decide
  · exact Or.inl rfl

theorem mixed_row_code099_index012 :
    MixedNaturalRow directData (99 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 99 12 2984 (44,36) (-1)
  · change directData.mixedMaps[99]!.pairNumbers[12]! = 2984
    rw [mixed_numbers_code099]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (44,36) 3 0 0 6 99
      masks044 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[99]!.signs[12]! = (-1)
    rw [mixed_signs_code099]
    decide
  · exact Or.inr rfl

theorem mixed_row_code099_index013 :
    MixedNaturalRow directData (99 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 99 13 3104 (46,22) (-1)
  · change directData.mixedMaps[99]!.pairNumbers[13]! = 3104
    rw [mixed_numbers_code099]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (46,22) 1 2 2 4 99
      masks046 masks022 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[99]!.signs[13]! = (-1)
    rw [mixed_signs_code099]
    decide
  · exact Or.inr rfl

theorem mixed_row_code099_index014 :
    MixedNaturalRow directData (99 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 99 14 3616 (53,65) 1
  · change directData.mixedMaps[99]!.pairNumbers[14]! = 3616
    rw [mixed_numbers_code099]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (53,65) 1 5 2 3 99
      masks053 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[99]!.signs[14]! = 1
    rw [mixed_signs_code099]
    decide
  · exact Or.inl rfl

theorem mixed_row_code099_index015 :
    MixedNaturalRow directData (99 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 99 15 3748 (55,63) 1
  · change directData.mixedMaps[99]!.pairNumbers[15]! = 3748
    rw [mixed_numbers_code099]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (55,63) 3 3 0 5 99
      masks055 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[99]!.signs[15]! = 1
    rw [mixed_signs_code099]
    decide
  · exact Or.inl rfl

theorem mixed_row_code099_index016 :
    MixedNaturalRow directData (99 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 99 16 4276 (63,55) 1
  · change directData.mixedMaps[99]!.pairNumbers[16]! = 4276
    rw [mixed_numbers_code099]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (63,55) 0 5 3 3 99
      masks063 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[99]!.signs[16]! = 1
    rw [mixed_signs_code099]
    decide
  · exact Or.inl rfl

theorem mixed_row_code099_index017 :
    MixedNaturalRow directData (99 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 99 17 4408 (65,53) 1
  · change directData.mixedMaps[99]!.pairNumbers[17]! = 4408
    rw [mixed_numbers_code099]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (65,53) 2 3 1 5 99
      masks065 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[99]!.signs[17]! = 1
    rw [mixed_signs_code099]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code099 :
    ∀ i : Fin ((mixedCoordinates directData).gram 99).dimension,
      MixedRowSound directData (99 : Fin 256) i := by
  apply mixed_rows_of_natural directData 99 18 mixed_dimension_code099
  intro j
  fin_cases j
  · exact mixed_row_code099_index000
  · exact mixed_row_code099_index001
  · exact mixed_row_code099_index002
  · exact mixed_row_code099_index003
  · exact mixed_row_code099_index004
  · exact mixed_row_code099_index005
  · exact mixed_row_code099_index006
  · exact mixed_row_code099_index007
  · exact mixed_row_code099_index008
  · exact mixed_row_code099_index009
  · exact mixed_row_code099_index010
  · exact mixed_row_code099_index011
  · exact mixed_row_code099_index012
  · exact mixed_row_code099_index013
  · exact mixed_row_code099_index014
  · exact mixed_row_code099_index015
  · exact mixed_row_code099_index016
  · exact mixed_row_code099_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data
