/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/RowsPart13
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/RowsPart13.holo_row_code205_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes192Data.FactsPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code205_index000 :
    HoloNaturalRow directData (205 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 205 0 173 (sortPair 2 42) 1
  · change directData.holoMaps[205]!.pairNumbers[0]! = 173
    rw [holo_numbers_code205]
    decide
  · exact row_decode_of_list_query directData 173 (sortPair 2 42) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 42) 8 8 5 4 205
      masks002 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[205]!.signs[0]! = 1
    rw [holo_signs_code205]
    decide
  · exact Or.inl rfl

theorem holo_row_code205_index001 :
    HoloNaturalRow directData (205 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 205 1 539 (sortPair 8 39) 1
  · change directData.holoMaps[205]!.pairNumbers[1]! = 539
    rw [holo_numbers_code205]
    decide
  · exact row_decode_of_list_query directData 539 (sortPair 8 39) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 8 39) 4 4 9 8 205
      masks008 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[205]!.signs[1]! = 1
    rw [holo_signs_code205]
    decide
  · exact Or.inl rfl

theorem holo_row_code205_index002 :
    HoloNaturalRow directData (205 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 205 2 652 (sortPair 10 37) 1
  · change directData.holoMaps[205]!.pairNumbers[2]! = 652
    rw [holo_numbers_code205]
    decide
  · exact row_decode_of_list_query directData 652 (sortPair 10 37) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 37) 12 12 1 0 205
      masks010 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[205]!.signs[2]! = 1
    rw [holo_signs_code205]
    decide
  · exact Or.inl rfl

theorem holo_row_code205_index003 :
    HoloNaturalRow directData (205 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 205 3 598 (sortPair 9 40) (-1)
  · change directData.holoMaps[205]!.pairNumbers[3]! = 598
    rw [holo_numbers_code205]
    decide
  · exact row_decode_of_list_query directData 598 (sortPair 9 40) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 9 40) 12 4 1 8 205
      masks009 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[205]!.signs[3]! = (-1)
    rw [holo_signs_code205]
    decide
  · exact Or.inr rfl

theorem holo_row_code205_index004 :
    HoloNaturalRow directData (205 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 205 4 709 (sortPair 11 38) (-1)
  · change directData.holoMaps[205]!.pairNumbers[4]! = 709
    rw [holo_numbers_code205]
    decide
  · exact row_decode_of_list_query directData 709 (sortPair 11 38) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 38) 4 12 9 0 205
      masks011 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[205]!.signs[4]! = (-1)
    rw [holo_signs_code205]
    decide
  · exact Or.inr rfl

theorem holo_row_code205_index005 :
    HoloNaturalRow directData (205 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 205 5 424 (sortPair 6 43) (-1)
  · change directData.holoMaps[205]!.pairNumbers[5]! = 424
    rw [holo_numbers_code205]
    decide
  · exact row_decode_of_list_query directData 424 (sortPair 6 43) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 43) 12 8 1 4 205
      masks006 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[205]!.signs[5]! = (-1)
    rw [holo_signs_code205]
    decide
  · exact Or.inr rfl

theorem holo_row_code205_index006 :
    HoloNaturalRow directData (205 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 205 6 874 (sortPair 14 41) (-1)
  · change directData.holoMaps[205]!.pairNumbers[6]! = 874
    rw [holo_numbers_code205]
    decide
  · exact row_decode_of_list_query directData 874 (sortPair 14 41) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 41) 8 12 5 0 205
      masks014 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[205]!.signs[6]! = (-1)
    rw [holo_signs_code205]
    decide
  · exact Or.inr rfl

theorem holo_row_code205_index007 :
    HoloNaturalRow directData (205 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 205 7 2120 (sortPair 49 62) 1
  · change directData.holoMaps[205]!.pairNumbers[7]! = 2120
    rw [holo_numbers_code205]
    decide
  · exact row_decode_of_list_query directData 2120 (sortPair 49 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 49 62) 9 9 4 5 205
      masks049 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[205]!.signs[7]! = 1
    rw [holo_signs_code205]
    decide
  · exact Or.inl rfl

theorem holo_row_code205_index008 :
    HoloNaturalRow directData (205 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 205 8 2165 (sortPair 52 59) 1
  · change directData.holoMaps[205]!.pairNumbers[8]! = 2165
    rw [holo_numbers_code205]
    decide
  · exact row_decode_of_list_query directData 2165 (sortPair 52 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 52 59) 5 5 8 9 205
      masks052 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[205]!.signs[8]! = 1
    rw [holo_signs_code205]
    decide
  · exact Or.inl rfl

theorem holo_rows_code205 :
    ∀ i : Fin ((holoCoordinates directData).gram 205).dimension,
      HoloRowSound directData (205 : Fin 256) i := by
  apply holo_rows_of_natural directData 205 9 holo_dimension_code205
  intro j
  fin_cases j
  · exact holo_row_code205_index000
  · exact holo_row_code205_index001
  · exact holo_row_code205_index002
  · exact holo_row_code205_index003
  · exact holo_row_code205_index004
  · exact holo_row_code205_index005
  · exact holo_row_code205_index006
  · exact holo_row_code205_index007
  · exact holo_row_code205_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code205_index000 :
    MixedNaturalRow directData (205 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 205 0 176 (2,42) 1
  · change directData.mixedMaps[205]!.pairNumbers[0]! = 176
    rw [mixed_numbers_code205]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (2,42) 8 8 5 4 205
      masks002 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[205]!.signs[0]! = 1
    rw [mixed_signs_code205]
    decide
  · exact Or.inl rfl

theorem mixed_row_code205_index001 :
    MixedNaturalRow directData (205 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 205 1 575 (8,39) 1
  · change directData.mixedMaps[205]!.pairNumbers[1]! = 575
    rw [mixed_numbers_code205]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (8,39) 4 4 9 8 205
      masks008 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[205]!.signs[1]! = 1
    rw [mixed_signs_code205]
    decide
  · exact Or.inl rfl

theorem mixed_row_code205_index002 :
    MixedNaturalRow directData (205 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 205 2 707 (10,37) 1
  · change directData.mixedMaps[205]!.pairNumbers[2]! = 707
    rw [mixed_numbers_code205]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (10,37) 12 12 1 0 205
      masks010 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[205]!.signs[2]! = 1
    rw [mixed_signs_code205]
    decide
  · exact Or.inl rfl

theorem mixed_row_code205_index003 :
    MixedNaturalRow directData (205 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 205 3 643 (9,40) (-1)
  · change directData.mixedMaps[205]!.pairNumbers[3]! = 643
    rw [mixed_numbers_code205]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (9,40) 12 4 1 8 205
      masks009 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[205]!.signs[3]! = (-1)
    rw [mixed_signs_code205]
    decide
  · exact Or.inr rfl

theorem mixed_row_code205_index004 :
    MixedNaturalRow directData (205 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 205 4 775 (11,38) (-1)
  · change directData.mixedMaps[205]!.pairNumbers[4]! = 775
    rw [mixed_numbers_code205]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (11,38) 4 12 9 0 205
      masks011 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[205]!.signs[4]! = (-1)
    rw [mixed_signs_code205]
    decide
  · exact Or.inr rfl

theorem mixed_row_code205_index005 :
    MixedNaturalRow directData (205 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 205 5 445 (6,43) (-1)
  · change directData.mixedMaps[205]!.pairNumbers[5]! = 445
    rw [mixed_numbers_code205]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (6,43) 12 8 1 4 205
      masks006 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[205]!.signs[5]! = (-1)
    rw [mixed_signs_code205]
    decide
  · exact Or.inr rfl

theorem mixed_row_code205_index006 :
    MixedNaturalRow directData (205 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 205 6 979 (14,41) (-1)
  · change directData.mixedMaps[205]!.pairNumbers[6]! = 979
    rw [mixed_numbers_code205]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (14,41) 8 12 5 0 205
      masks014 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[205]!.signs[6]! = (-1)
    rw [mixed_signs_code205]
    decide
  · exact Or.inr rfl

theorem mixed_row_code205_index007 :
    MixedNaturalRow directData (205 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 205 7 2489 (37,10) 1
  · change directData.mixedMaps[205]!.pairNumbers[7]! = 2489
    rw [mixed_numbers_code205]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (37,10) 1 0 12 12 205
      masks037 masks010 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[205]!.signs[7]! = 1
    rw [mixed_signs_code205]
    decide
  · exact Or.inl rfl

theorem mixed_row_code205_index008 :
    MixedNaturalRow directData (205 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 205 8 2621 (39,8) 1
  · change directData.mixedMaps[205]!.pairNumbers[8]! = 2621
    rw [mixed_numbers_code205]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (39,8) 9 8 4 4 205
      masks039 masks008 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[205]!.signs[8]! = 1
    rw [mixed_signs_code205]
    decide
  · exact Or.inl rfl

theorem mixed_row_code205_index009 :
    MixedNaturalRow directData (205 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 205 9 2557 (38,11) (-1)
  · change directData.mixedMaps[205]!.pairNumbers[9]! = 2557
    rw [mixed_numbers_code205]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (38,11) 9 0 4 12 205
      masks038 masks011 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[205]!.signs[9]! = (-1)
    rw [mixed_signs_code205]
    decide
  · exact Or.inr rfl

theorem mixed_row_code205_index010 :
    MixedNaturalRow directData (205 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 205 10 2689 (40,9) (-1)
  · change directData.mixedMaps[205]!.pairNumbers[10]! = 2689
    rw [mixed_numbers_code205]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (40,9) 1 8 12 4 205
      masks040 masks009 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[205]!.signs[10]! = (-1)
    rw [mixed_signs_code205]
    decide
  · exact Or.inr rfl

theorem mixed_row_code205_index011 :
    MixedNaturalRow directData (205 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 205 11 2816 (42,2) 1
  · change directData.mixedMaps[205]!.pairNumbers[11]! = 2816
    rw [mixed_numbers_code205]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (42,2) 5 4 8 8 205
      masks042 masks002 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[205]!.signs[11]! = 1
    rw [mixed_signs_code205]
    decide
  · exact Or.inl rfl

theorem mixed_row_code205_index012 :
    MixedNaturalRow directData (205 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 205 12 2761 (41,14) (-1)
  · change directData.mixedMaps[205]!.pairNumbers[12]! = 2761
    rw [mixed_numbers_code205]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (41,14) 5 0 8 12 205
      masks041 masks014 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[205]!.signs[12]! = (-1)
    rw [mixed_signs_code205]
    decide
  · exact Or.inr rfl

theorem mixed_row_code205_index013 :
    MixedNaturalRow directData (205 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 205 13 2887 (43,6) (-1)
  · change directData.mixedMaps[205]!.pairNumbers[13]! = 2887
    rw [mixed_numbers_code205]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (43,6) 1 4 12 8 205
      masks043 masks006 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[205]!.signs[13]! = (-1)
    rw [mixed_signs_code205]
    decide
  · exact Or.inr rfl

theorem mixed_row_code205_index014 :
    MixedNaturalRow directData (205 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 205 14 3345 (49,62) 1
  · change directData.mixedMaps[205]!.pairNumbers[14]! = 3345
    rw [mixed_numbers_code205]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (49,62) 9 9 4 5 205
      masks049 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[205]!.signs[14]! = 1
    rw [mixed_signs_code205]
    decide
  · exact Or.inl rfl

theorem mixed_row_code205_index015 :
    MixedNaturalRow directData (205 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 205 15 3543 (52,59) 1
  · change directData.mixedMaps[205]!.pairNumbers[15]! = 3543
    rw [mixed_numbers_code205]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (52,59) 5 5 8 9 205
      masks052 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[205]!.signs[15]! = 1
    rw [mixed_signs_code205]
    decide
  · exact Or.inl rfl

theorem mixed_row_code205_index016 :
    MixedNaturalRow directData (205 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 205 16 4005 (59,52) 1
  · change directData.mixedMaps[205]!.pairNumbers[16]! = 4005
    rw [mixed_numbers_code205]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (59,52) 8 9 5 5 205
      masks059 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[205]!.signs[16]! = 1
    rw [mixed_signs_code205]
    decide
  · exact Or.inl rfl

theorem mixed_row_code205_index017 :
    MixedNaturalRow directData (205 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 205 17 4203 (62,49) 1
  · change directData.mixedMaps[205]!.pairNumbers[17]! = 4203
    rw [mixed_numbers_code205]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (62,49) 4 5 9 9 205
      masks062 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[205]!.signs[17]! = 1
    rw [mixed_signs_code205]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code205 :
    ∀ i : Fin ((mixedCoordinates directData).gram 205).dimension,
      MixedRowSound directData (205 : Fin 256) i := by
  apply mixed_rows_of_natural directData 205 18 mixed_dimension_code205
  intro j
  fin_cases j
  · exact mixed_row_code205_index000
  · exact mixed_row_code205_index001
  · exact mixed_row_code205_index002
  · exact mixed_row_code205_index003
  · exact mixed_row_code205_index004
  · exact mixed_row_code205_index005
  · exact mixed_row_code205_index006
  · exact mixed_row_code205_index007
  · exact mixed_row_code205_index008
  · exact mixed_row_code205_index009
  · exact mixed_row_code205_index010
  · exact mixed_row_code205_index011
  · exact mixed_row_code205_index012
  · exact mixed_row_code205_index013
  · exact mixed_row_code205_index014
  · exact mixed_row_code205_index015
  · exact mixed_row_code205_index016
  · exact mixed_row_code205_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data
