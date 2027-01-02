/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/RowsPart07
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/RowsPart07.holo_row_code103_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes096Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code103_index000 :
    HoloNaturalRow directData (103 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 103 0 545 (sortPair 8 45) 1
  · change directData.holoMaps[103]!.pairNumbers[0]! = 545
    rw [holo_numbers_code103]
    decide
  · exact row_decode_of_list_query directData 545 (sortPair 8 45) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 8 45) 4 4 3 2 103
      masks008 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[103]!.signs[0]! = 1
    rw [holo_signs_code103]
    decide
  · exact Or.inl rfl

theorem holo_row_code103_index001 :
    HoloNaturalRow directData (103 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 103 1 1307 (sortPair 23 42) 1
  · change directData.holoMaps[103]!.pairNumbers[1]! = 1307
    rw [holo_numbers_code103]
    decide
  · exact row_decode_of_list_query directData 1307 (sortPair 23 42) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 23 42) 2 2 5 4 103
      masks023 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[103]!.signs[1]! = 1
    rw [holo_signs_code103]
    decide
  · exact Or.inl rfl

theorem holo_row_code103_index002 :
    HoloNaturalRow directData (103 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 103 2 1507 (sortPair 28 37) 1
  · change directData.holoMaps[103]!.pairNumbers[2]! = 1507
    rw [holo_numbers_code103]
    decide
  · exact row_decode_of_list_query directData 1507 (sortPair 28 37) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 28 37) 6 6 1 0 103
      masks028 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[103]!.signs[2]! = 1
    rw [holo_signs_code103]
    decide
  · exact Or.inl rfl

theorem holo_row_code103_index003 :
    HoloNaturalRow directData (103 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 103 3 1474 (sortPair 27 43) (-1)
  · change directData.holoMaps[103]!.pairNumbers[3]! = 1474
    rw [holo_numbers_code103]
    decide
  · exact row_decode_of_list_query directData 1474 (sortPair 27 43) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 27 43) 6 2 1 4 103
      masks027 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[103]!.signs[3]! = (-1)
    rw [holo_signs_code103]
    decide
  · exact Or.inr rfl

theorem holo_row_code103_index004 :
    HoloNaturalRow directData (103 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 103 4 1549 (sortPair 29 41) (-1)
  · change directData.holoMaps[103]!.pairNumbers[4]! = 1549
    rw [holo_numbers_code103]
    decide
  · exact row_decode_of_list_query directData 1549 (sortPair 29 41) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 29 41) 2 6 5 0 103
      masks029 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[103]!.signs[4]! = (-1)
    rw [holo_signs_code103]
    decide
  · exact Or.inr rfl

theorem holo_row_code103_index005 :
    HoloNaturalRow directData (103 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 103 5 1222 (sortPair 21 46) (-1)
  · change directData.holoMaps[103]!.pairNumbers[5]! = 1222
    rw [holo_numbers_code103]
    decide
  · exact row_decode_of_list_query directData 1222 (sortPair 21 46) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 21 46) 6 4 1 2 103
      masks021 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[103]!.signs[5]! = (-1)
    rw [holo_signs_code103]
    decide
  · exact Or.inr rfl

theorem holo_row_code103_index006 :
    HoloNaturalRow directData (103 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 103 6 1759 (sortPair 35 44) (-1)
  · change directData.holoMaps[103]!.pairNumbers[6]! = 1759
    rw [holo_numbers_code103]
    decide
  · exact row_decode_of_list_query directData 1759 (sortPair 35 44) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 35 44) 4 6 3 0 103
      masks035 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[103]!.signs[6]! = (-1)
    rw [holo_signs_code103]
    decide
  · exact Or.inr rfl

theorem holo_row_code103_index007 :
    HoloNaturalRow directData (103 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 103 7 2171 (sortPair 52 65) 1
  · change directData.holoMaps[103]!.pairNumbers[7]! = 2171
    rw [holo_numbers_code103]
    decide
  · exact row_decode_of_list_query directData 2171 (sortPair 52 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 52 65) 5 5 2 3 103
      masks052 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[103]!.signs[7]! = 1
    rw [holo_signs_code103]
    decide
  · exact Or.inl rfl

theorem holo_row_code103_index008 :
    HoloNaturalRow directData (103 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 103 8 2207 (sortPair 55 62) 1
  · change directData.holoMaps[103]!.pairNumbers[8]! = 2207
    rw [holo_numbers_code103]
    decide
  · exact row_decode_of_list_query directData 2207 (sortPair 55 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 55 62) 3 3 4 5 103
      masks055 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[103]!.signs[8]! = 1
    rw [holo_signs_code103]
    decide
  · exact Or.inl rfl

theorem holo_rows_code103 :
    ∀ i : Fin ((holoCoordinates directData).gram 103).dimension,
      HoloRowSound directData (103 : Fin 256) i := by
  apply holo_rows_of_natural directData 103 9 holo_dimension_code103
  intro j
  fin_cases j
  · exact holo_row_code103_index000
  · exact holo_row_code103_index001
  · exact holo_row_code103_index002
  · exact holo_row_code103_index003
  · exact holo_row_code103_index004
  · exact holo_row_code103_index005
  · exact holo_row_code103_index006
  · exact holo_row_code103_index007
  · exact holo_row_code103_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code103_index000 :
    MixedNaturalRow directData (103 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 103 0 581 (8,45) 1
  · change directData.mixedMaps[103]!.pairNumbers[0]! = 581
    rw [mixed_numbers_code103]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (8,45) 4 4 3 2 103
      masks008 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[103]!.signs[0]! = 1
    rw [mixed_signs_code103]
    decide
  · exact Or.inl rfl

theorem mixed_row_code103_index001 :
    MixedNaturalRow directData (103 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 103 1 1583 (23,42) 1
  · change directData.mixedMaps[103]!.pairNumbers[1]! = 1583
    rw [mixed_numbers_code103]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (23,42) 2 2 5 4 103
      masks023 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[103]!.signs[1]! = 1
    rw [mixed_signs_code103]
    decide
  · exact Or.inl rfl

theorem mixed_row_code103_index002 :
    MixedNaturalRow directData (103 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 103 2 1913 (28,37) 1
  · change directData.mixedMaps[103]!.pairNumbers[2]! = 1913
    rw [mixed_numbers_code103]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (28,37) 6 6 1 0 103
      masks028 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[103]!.signs[2]! = 1
    rw [mixed_signs_code103]
    decide
  · exact Or.inl rfl

theorem mixed_row_code103_index003 :
    MixedNaturalRow directData (103 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 103 3 1852 (27,43) (-1)
  · change directData.mixedMaps[103]!.pairNumbers[3]! = 1852
    rw [mixed_numbers_code103]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (27,43) 6 2 1 4 103
      masks027 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[103]!.signs[3]! = (-1)
    rw [mixed_signs_code103]
    decide
  · exact Or.inr rfl

theorem mixed_row_code103_index004 :
    MixedNaturalRow directData (103 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 103 4 1984 (29,41) (-1)
  · change directData.mixedMaps[103]!.pairNumbers[4]! = 1984
    rw [mixed_numbers_code103]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (29,41) 2 6 5 0 103
      masks029 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[103]!.signs[4]! = (-1)
    rw [mixed_signs_code103]
    decide
  · exact Or.inr rfl

theorem mixed_row_code103_index005 :
    MixedNaturalRow directData (103 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 103 5 1453 (21,46) (-1)
  · change directData.mixedMaps[103]!.pairNumbers[5]! = 1453
    rw [mixed_numbers_code103]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (21,46) 6 4 1 2 103
      masks021 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[103]!.signs[5]! = (-1)
    rw [mixed_signs_code103]
    decide
  · exact Or.inr rfl

theorem mixed_row_code103_index006 :
    MixedNaturalRow directData (103 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 103 6 2389 (35,44) (-1)
  · change directData.mixedMaps[103]!.pairNumbers[6]! = 2389
    rw [mixed_numbers_code103]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (35,44) 4 6 3 0 103
      masks035 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[103]!.signs[6]! = (-1)
    rw [mixed_signs_code103]
    decide
  · exact Or.inr rfl

theorem mixed_row_code103_index007 :
    MixedNaturalRow directData (103 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 103 7 2507 (37,28) 1
  · change directData.mixedMaps[103]!.pairNumbers[7]! = 2507
    rw [mixed_numbers_code103]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (37,28) 1 0 6 6 103
      masks037 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[103]!.signs[7]! = 1
    rw [mixed_signs_code103]
    decide
  · exact Or.inl rfl

theorem mixed_row_code103_index008 :
    MixedNaturalRow directData (103 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 103 8 2837 (42,23) 1
  · change directData.mixedMaps[103]!.pairNumbers[8]! = 2837
    rw [mixed_numbers_code103]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (42,23) 5 4 2 2 103
      masks042 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[103]!.signs[8]! = 1
    rw [mixed_signs_code103]
    decide
  · exact Or.inl rfl

theorem mixed_row_code103_index009 :
    MixedNaturalRow directData (103 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 103 9 2776 (41,29) (-1)
  · change directData.mixedMaps[103]!.pairNumbers[9]! = 2776
    rw [mixed_numbers_code103]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (41,29) 5 0 2 6 103
      masks041 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[103]!.signs[9]! = (-1)
    rw [mixed_signs_code103]
    decide
  · exact Or.inr rfl

theorem mixed_row_code103_index010 :
    MixedNaturalRow directData (103 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 103 10 2908 (43,27) (-1)
  · change directData.mixedMaps[103]!.pairNumbers[10]! = 2908
    rw [mixed_numbers_code103]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (43,27) 1 4 6 2 103
      masks043 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[103]!.signs[10]! = (-1)
    rw [mixed_signs_code103]
    decide
  · exact Or.inr rfl

theorem mixed_row_code103_index011 :
    MixedNaturalRow directData (103 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 103 11 3023 (45,8) 1
  · change directData.mixedMaps[103]!.pairNumbers[11]! = 3023
    rw [mixed_numbers_code103]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (45,8) 3 2 4 4 103
      masks045 masks008 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[103]!.signs[11]! = 1
    rw [mixed_signs_code103]
    decide
  · exact Or.inl rfl

theorem mixed_row_code103_index012 :
    MixedNaturalRow directData (103 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 103 12 2983 (44,35) (-1)
  · change directData.mixedMaps[103]!.pairNumbers[12]! = 2983
    rw [mixed_numbers_code103]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (44,35) 3 0 4 6 103
      masks044 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[103]!.signs[12]! = (-1)
    rw [mixed_signs_code103]
    decide
  · exact Or.inr rfl

theorem mixed_row_code103_index013 :
    MixedNaturalRow directData (103 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 103 13 3103 (46,21) (-1)
  · change directData.mixedMaps[103]!.pairNumbers[13]! = 3103
    rw [mixed_numbers_code103]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (46,21) 1 2 6 4 103
      masks046 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[103]!.signs[13]! = (-1)
    rw [mixed_signs_code103]
    decide
  · exact Or.inr rfl

theorem mixed_row_code103_index014 :
    MixedNaturalRow directData (103 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 103 14 3549 (52,65) 1
  · change directData.mixedMaps[103]!.pairNumbers[14]! = 3549
    rw [mixed_numbers_code103]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (52,65) 5 5 2 3 103
      masks052 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[103]!.signs[14]! = 1
    rw [mixed_signs_code103]
    decide
  · exact Or.inl rfl

theorem mixed_row_code103_index015 :
    MixedNaturalRow directData (103 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 103 15 3747 (55,62) 1
  · change directData.mixedMaps[103]!.pairNumbers[15]! = 3747
    rw [mixed_numbers_code103]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (55,62) 3 3 4 5 103
      masks055 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[103]!.signs[15]! = 1
    rw [mixed_signs_code103]
    decide
  · exact Or.inl rfl

theorem mixed_row_code103_index016 :
    MixedNaturalRow directData (103 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 103 16 4209 (62,55) 1
  · change directData.mixedMaps[103]!.pairNumbers[16]! = 4209
    rw [mixed_numbers_code103]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (62,55) 4 5 3 3 103
      masks062 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[103]!.signs[16]! = 1
    rw [mixed_signs_code103]
    decide
  · exact Or.inl rfl

theorem mixed_row_code103_index017 :
    MixedNaturalRow directData (103 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 103 17 4407 (65,52) 1
  · change directData.mixedMaps[103]!.pairNumbers[17]! = 4407
    rw [mixed_numbers_code103]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (65,52) 2 3 5 5 103
      masks065 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[103]!.signs[17]! = 1
    rw [mixed_signs_code103]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code103 :
    ∀ i : Fin ((mixedCoordinates directData).gram 103).dimension,
      MixedRowSound directData (103 : Fin 256) i := by
  apply mixed_rows_of_natural directData 103 18 mixed_dimension_code103
  intro j
  fin_cases j
  · exact mixed_row_code103_index000
  · exact mixed_row_code103_index001
  · exact mixed_row_code103_index002
  · exact mixed_row_code103_index003
  · exact mixed_row_code103_index004
  · exact mixed_row_code103_index005
  · exact mixed_row_code103_index006
  · exact mixed_row_code103_index007
  · exact mixed_row_code103_index008
  · exact mixed_row_code103_index009
  · exact mixed_row_code103_index010
  · exact mixed_row_code103_index011
  · exact mixed_row_code103_index012
  · exact mixed_row_code103_index013
  · exact mixed_row_code103_index014
  · exact mixed_row_code103_index015
  · exact mixed_row_code103_index016
  · exact mixed_row_code103_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data
