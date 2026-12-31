/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/RowsPart06
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/RowsPart06.holo_row_code102_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes096Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code102_index000 :
    HoloNaturalRow directData (102 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 102 0 28 (sortPair 0 28) 1
  · change directData.holoMaps[102]!.pairNumbers[0]! = 28
    rw [holo_numbers_code102]
    decide
  · exact row_decode_of_list_query directData 28 (sortPair 0 28) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 28) 0 0 6 6 102
      masks000 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[102]!.signs[0]! = 1
    rw [holo_signs_code102]
    decide
  · exact Or.inl rfl

theorem holo_row_code102_index001 :
    HoloNaturalRow directData (102 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 102 1 523 (sortPair 8 23) 1
  · change directData.holoMaps[102]!.pairNumbers[1]! = 523
    rw [holo_numbers_code102]
    decide
  · exact row_decode_of_list_query directData 523 (sortPair 8 23) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 8 23) 4 4 2 2 102
      masks008 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[102]!.signs[1]! = 1
    rw [holo_signs_code102]
    decide
  · exact Or.inl rfl

theorem holo_row_code102_index002 :
    HoloNaturalRow directData (102 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 102 2 582 (sortPair 9 24) 1
  · change directData.holoMaps[102]!.pairNumbers[2]! = 582
    rw [holo_numbers_code102]
    decide
  · exact row_decode_of_list_query directData 582 (sortPair 9 24) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 9 24) 12 4 10 2 102
      masks009 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[102]!.signs[2]! = 1
    rw [holo_signs_code102]
    decide
  · exact Or.inl rfl

theorem holo_row_code102_index003 :
    HoloNaturalRow directData (102 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 102 3 640 (sortPair 10 25) 1
  · change directData.holoMaps[102]!.pairNumbers[3]! = 640
    rw [holo_numbers_code102]
    decide
  · exact row_decode_of_list_query directData 640 (sortPair 10 25) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 25) 12 12 10 10 102
      masks010 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[102]!.signs[3]! = 1
    rw [holo_signs_code102]
    decide
  · exact Or.inl rfl

theorem holo_row_code102_index004 :
    HoloNaturalRow directData (102 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 102 4 697 (sortPair 11 26) 1
  · change directData.holoMaps[102]!.pairNumbers[4]! = 697
    rw [holo_numbers_code102]
    decide
  · exact row_decode_of_list_query directData 697 (sortPair 11 26) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 26) 4 12 2 10 102
      masks011 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[102]!.signs[4]! = 1
    rw [holo_signs_code102]
    decide
  · exact Or.inl rfl

theorem holo_row_code102_index005 :
    HoloNaturalRow directData (102 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 102 5 1956 (sortPair 42 45) 1
  · change directData.holoMaps[102]!.pairNumbers[5]! = 1956
    rw [holo_numbers_code102]
    decide
  · exact row_decode_of_list_query directData 1956 (sortPair 42 45) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 42 45) 5 4 3 2 102
      masks042 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[102]!.signs[5]! = 1
    rw [holo_signs_code102]
    decide
  · exact Or.inl rfl

theorem holo_row_code102_index006 :
    HoloNaturalRow directData (102 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 102 6 2161 (sortPair 52 55) 1
  · change directData.holoMaps[102]!.pairNumbers[6]! = 2161
    rw [holo_numbers_code102]
    decide
  · exact row_decode_of_list_query directData 2161 (sortPair 52 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 52 55) 5 5 3 3 102
      masks052 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[102]!.signs[6]! = 1
    rw [holo_signs_code102]
    decide
  · exact Or.inl rfl

theorem holo_row_code102_index007 :
    HoloNaturalRow directData (102 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 102 7 2266 (sortPair 62 65) 1
  · change directData.holoMaps[102]!.pairNumbers[7]! = 2266
    rw [holo_numbers_code102]
    decide
  · exact row_decode_of_list_query directData 2266 (sortPair 62 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 62 65) 4 5 2 3 102
      masks062 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[102]!.signs[7]! = 1
    rw [holo_signs_code102]
    decide
  · exact Or.inl rfl

theorem holo_row_code102_index008 :
    HoloNaturalRow directData (102 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 102 8 287 (sortPair 4 29) (-1)
  · change directData.holoMaps[102]!.pairNumbers[8]! = 287
    rw [holo_numbers_code102]
    decide
  · exact row_decode_of_list_query directData 287 (sortPair 4 29) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 29) 4 0 2 6 102
      masks004 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[102]!.signs[8]! = (-1)
    rw [holo_signs_code102]
    decide
  · exact Or.inr rfl

theorem holo_row_code102_index009 :
    HoloNaturalRow directData (102 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 102 9 753 (sortPair 12 27) (-1)
  · change directData.holoMaps[102]!.pairNumbers[9]! = 753
    rw [holo_numbers_code102]
    decide
  · exact row_decode_of_list_query directData 753 (sortPair 12 27) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 12 27) 0 4 6 2 102
      masks012 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[102]!.signs[9]! = (-1)
    rw [holo_signs_code102]
    decide
  · exact Or.inr rfl

theorem holo_row_code102_index010 :
    HoloNaturalRow directData (102 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 102 10 971 (sortPair 16 35) (-1)
  · change directData.holoMaps[102]!.pairNumbers[10]! = 971
    rw [holo_numbers_code102]
    decide
  · exact row_decode_of_list_query directData 971 (sortPair 16 35) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 16 35) 2 0 4 6 102
      masks016 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[102]!.signs[10]! = (-1)
    rw [holo_signs_code102]
    decide
  · exact Or.inr rfl

theorem holo_row_code102_index011 :
    HoloNaturalRow directData (102 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 102 11 1206 (sortPair 21 30) (-1)
  · change directData.holoMaps[102]!.pairNumbers[11]! = 1206
    rw [holo_numbers_code102]
    decide
  · exact row_decode_of_list_query directData 1206 (sortPair 21 30) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 21 30) 6 4 0 2 102
      masks021 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[102]!.signs[11]! = (-1)
    rw [holo_signs_code102]
    decide
  · exact Or.inr rfl

theorem holo_row_code102_index012 :
    HoloNaturalRow directData (102 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 102 12 1166 (sortPair 20 36) 1
  · change directData.holoMaps[102]!.pairNumbers[12]! = 1166
    rw [holo_numbers_code102]
    decide
  · exact row_decode_of_list_query directData 1166 (sortPair 20 36) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 20 36) 6 0 0 6 102
      masks020 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[102]!.signs[12]! = 1
    rw [holo_signs_code102]
    decide
  · exact Or.inl rfl

theorem holo_row_code102_index013 :
    HoloNaturalRow directData (102 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 102 13 1255 (sortPair 22 34) 1
  · change directData.holoMaps[102]!.pairNumbers[13]! = 1255
    rw [holo_numbers_code102]
    decide
  · exact row_decode_of_list_query directData 1255 (sortPair 22 34) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 22 34) 2 4 4 2 102
      masks022 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[102]!.signs[13]! = 1
    rw [holo_signs_code102]
    decide
  · exact Or.inl rfl

theorem holo_rows_code102 :
    ∀ i : Fin ((holoCoordinates directData).gram 102).dimension,
      HoloRowSound directData (102 : Fin 256) i := by
  apply holo_rows_of_natural directData 102 14 holo_dimension_code102
  intro j
  fin_cases j
  · exact holo_row_code102_index000
  · exact holo_row_code102_index001
  · exact holo_row_code102_index002
  · exact holo_row_code102_index003
  · exact holo_row_code102_index004
  · exact holo_row_code102_index005
  · exact holo_row_code102_index006
  · exact holo_row_code102_index007
  · exact holo_row_code102_index008
  · exact holo_row_code102_index009
  · exact holo_row_code102_index010
  · exact holo_row_code102_index011
  · exact holo_row_code102_index012
  · exact holo_row_code102_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code102_index000 :
    MixedNaturalRow directData (102 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 102 0 28 (0,28) 1
  · change directData.mixedMaps[102]!.pairNumbers[0]! = 28
    rw [mixed_numbers_code102]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (0,28) 0 0 6 6 102
      masks000 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[102]!.signs[0]! = 1
    rw [mixed_signs_code102]
    decide
  · exact Or.inl rfl

theorem mixed_row_code102_index001 :
    MixedNaturalRow directData (102 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 102 1 559 (8,23) 1
  · change directData.mixedMaps[102]!.pairNumbers[1]! = 559
    rw [mixed_numbers_code102]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (8,23) 4 4 2 2 102
      masks008 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[102]!.signs[1]! = 1
    rw [mixed_signs_code102]
    decide
  · exact Or.inl rfl

theorem mixed_row_code102_index002 :
    MixedNaturalRow directData (102 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 102 2 627 (9,24) 1
  · change directData.mixedMaps[102]!.pairNumbers[2]! = 627
    rw [mixed_numbers_code102]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (9,24) 12 4 10 2 102
      masks009 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[102]!.signs[2]! = 1
    rw [mixed_signs_code102]
    decide
  · exact Or.inl rfl

theorem mixed_row_code102_index003 :
    MixedNaturalRow directData (102 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 102 3 695 (10,25) 1
  · change directData.mixedMaps[102]!.pairNumbers[3]! = 695
    rw [mixed_numbers_code102]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (10,25) 12 12 10 10 102
      masks010 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[102]!.signs[3]! = 1
    rw [mixed_signs_code102]
    decide
  · exact Or.inl rfl

theorem mixed_row_code102_index004 :
    MixedNaturalRow directData (102 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 102 4 763 (11,26) 1
  · change directData.mixedMaps[102]!.pairNumbers[4]! = 763
    rw [mixed_numbers_code102]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (11,26) 4 12 2 10 102
      masks011 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[102]!.signs[4]! = 1
    rw [mixed_signs_code102]
    decide
  · exact Or.inl rfl

theorem mixed_row_code102_index005 :
    MixedNaturalRow directData (102 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 102 5 2859 (42,45) 1
  · change directData.mixedMaps[102]!.pairNumbers[5]! = 2859
    rw [mixed_numbers_code102]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (42,45) 5 4 3 2 102
      masks042 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[102]!.signs[5]! = 1
    rw [mixed_signs_code102]
    decide
  · exact Or.inl rfl

theorem mixed_row_code102_index006 :
    MixedNaturalRow directData (102 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 102 6 3539 (52,55) 1
  · change directData.mixedMaps[102]!.pairNumbers[6]! = 3539
    rw [mixed_numbers_code102]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (52,55) 5 5 3 3 102
      masks052 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[102]!.signs[6]! = 1
    rw [mixed_signs_code102]
    decide
  · exact Or.inl rfl

theorem mixed_row_code102_index007 :
    MixedNaturalRow directData (102 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 102 7 4219 (62,65) 1
  · change directData.mixedMaps[102]!.pairNumbers[7]! = 4219
    rw [mixed_numbers_code102]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (62,65) 4 5 2 3 102
      masks062 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[102]!.signs[7]! = 1
    rw [mixed_signs_code102]
    decide
  · exact Or.inl rfl

theorem mixed_row_code102_index008 :
    MixedNaturalRow directData (102 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 102 8 297 (4,29) (-1)
  · change directData.mixedMaps[102]!.pairNumbers[8]! = 297
    rw [mixed_numbers_code102]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (4,29) 4 0 2 6 102
      masks004 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[102]!.signs[8]! = (-1)
    rw [mixed_signs_code102]
    decide
  · exact Or.inr rfl

theorem mixed_row_code102_index009 :
    MixedNaturalRow directData (102 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 102 9 831 (12,27) (-1)
  · change directData.mixedMaps[102]!.pairNumbers[9]! = 831
    rw [mixed_numbers_code102]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (12,27) 0 4 6 2 102
      masks012 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[102]!.signs[9]! = (-1)
    rw [mixed_signs_code102]
    decide
  · exact Or.inr rfl

theorem mixed_row_code102_index010 :
    MixedNaturalRow directData (102 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 102 10 1549 (23,8) 1
  · change directData.mixedMaps[102]!.pairNumbers[10]! = 1549
    rw [mixed_numbers_code102]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (23,8) 2 2 4 4 102
      masks023 masks008 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[102]!.signs[10]! = 1
    rw [mixed_signs_code102]
    decide
  · exact Or.inl rfl

theorem mixed_row_code102_index011 :
    MixedNaturalRow directData (102 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 102 11 1617 (24,9) 1
  · change directData.mixedMaps[102]!.pairNumbers[11]! = 1617
    rw [mixed_numbers_code102]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (24,9) 10 2 12 4 102
      masks024 masks009 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[102]!.signs[11]! = 1
    rw [mixed_signs_code102]
    decide
  · exact Or.inl rfl

theorem mixed_row_code102_index012 :
    MixedNaturalRow directData (102 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 102 12 1685 (25,10) 1
  · change directData.mixedMaps[102]!.pairNumbers[12]! = 1685
    rw [mixed_numbers_code102]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (25,10) 10 10 12 12 102
      masks025 masks010 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[102]!.signs[12]! = 1
    rw [mixed_signs_code102]
    decide
  · exact Or.inl rfl

theorem mixed_row_code102_index013 :
    MixedNaturalRow directData (102 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 102 13 1753 (26,11) 1
  · change directData.mixedMaps[102]!.pairNumbers[13]! = 1753
    rw [mixed_numbers_code102]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (26,11) 2 10 4 12 102
      masks026 masks011 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[102]!.signs[13]! = 1
    rw [mixed_signs_code102]
    decide
  · exact Or.inl rfl

theorem mixed_row_code102_index014 :
    MixedNaturalRow directData (102 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 102 14 3057 (45,42) 1
  · change directData.mixedMaps[102]!.pairNumbers[14]! = 3057
    rw [mixed_numbers_code102]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (45,42) 3 2 5 4 102
      masks045 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[102]!.signs[14]! = 1
    rw [mixed_signs_code102]
    decide
  · exact Or.inl rfl

theorem mixed_row_code102_index015 :
    MixedNaturalRow directData (102 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 102 15 3737 (55,52) 1
  · change directData.mixedMaps[102]!.pairNumbers[15]! = 3737
    rw [mixed_numbers_code102]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (55,52) 3 3 5 5 102
      masks055 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[102]!.signs[15]! = 1
    rw [mixed_signs_code102]
    decide
  · exact Or.inl rfl

theorem mixed_row_code102_index016 :
    MixedNaturalRow directData (102 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 102 16 4417 (65,62) 1
  · change directData.mixedMaps[102]!.pairNumbers[16]! = 4417
    rw [mixed_numbers_code102]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (65,62) 2 3 4 5 102
      masks065 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[102]!.signs[16]! = 1
    rw [mixed_signs_code102]
    decide
  · exact Or.inl rfl

theorem mixed_row_code102_index017 :
    MixedNaturalRow directData (102 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 102 17 1876 (28,0) 1
  · change directData.mixedMaps[102]!.pairNumbers[17]! = 1876
    rw [mixed_numbers_code102]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (28,0) 6 6 0 0 102
      masks028 masks000 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[102]!.signs[17]! = 1
    rw [mixed_signs_code102]
    decide
  · exact Or.inl rfl

theorem mixed_row_code102_index018 :
    MixedNaturalRow directData (102 : Fin 256) 18 := by
  apply mixed_natural_row_of_queries directData 102 18 1821 (27,12) (-1)
  · change directData.mixedMaps[102]!.pairNumbers[18]! = 1821
    rw [mixed_numbers_code102]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (27,12) 6 2 0 4 102
      masks027 masks012 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[102]!.signs[18]! = (-1)
    rw [mixed_signs_code102]
    decide
  · exact Or.inr rfl

theorem mixed_row_code102_index019 :
    MixedNaturalRow directData (102 : Fin 256) 19 := by
  apply mixed_natural_row_of_queries directData 102 19 1947 (29,4) (-1)
  · change directData.mixedMaps[102]!.pairNumbers[19]! = 1947
    rw [mixed_numbers_code102]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (29,4) 2 6 4 0 102
      masks029 masks004 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[102]!.signs[19]! = (-1)
    rw [mixed_signs_code102]
    decide
  · exact Or.inr rfl

theorem mixed_row_code102_index020 :
    MixedNaturalRow directData (102 : Fin 256) 20 := by
  apply mixed_natural_row_of_queries directData 102 20 1107 (16,35) (-1)
  · change directData.mixedMaps[102]!.pairNumbers[20]! = 1107
    rw [mixed_numbers_code102]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (16,35) 2 0 4 6 102
      masks016 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[102]!.signs[20]! = (-1)
    rw [mixed_signs_code102]
    decide
  · exact Or.inr rfl

theorem mixed_row_code102_index021 :
    MixedNaturalRow directData (102 : Fin 256) 21 := by
  apply mixed_natural_row_of_queries directData 102 21 1437 (21,30) (-1)
  · change directData.mixedMaps[102]!.pairNumbers[21]! = 1437
    rw [mixed_numbers_code102]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (21,30) 6 4 0 2 102
      masks021 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[102]!.signs[21]! = (-1)
    rw [mixed_signs_code102]
    decide
  · exact Or.inr rfl

theorem mixed_row_code102_index022 :
    MixedNaturalRow directData (102 : Fin 256) 22 := by
  apply mixed_natural_row_of_queries directData 102 22 1376 (20,36) 1
  · change directData.mixedMaps[102]!.pairNumbers[22]! = 1376
    rw [mixed_numbers_code102]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (20,36) 6 0 0 6 102
      masks020 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[102]!.signs[22]! = 1
    rw [mixed_signs_code102]
    decide
  · exact Or.inl rfl

theorem mixed_row_code102_index023 :
    MixedNaturalRow directData (102 : Fin 256) 23 := by
  apply mixed_natural_row_of_queries directData 102 23 1508 (22,34) 1
  · change directData.mixedMaps[102]!.pairNumbers[23]! = 1508
    rw [mixed_numbers_code102]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (22,34) 2 4 4 2 102
      masks022 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[102]!.signs[23]! = 1
    rw [mixed_signs_code102]
    decide
  · exact Or.inl rfl

theorem mixed_row_code102_index024 :
    MixedNaturalRow directData (102 : Fin 256) 24 := by
  apply mixed_natural_row_of_queries directData 102 24 2031 (30,21) (-1)
  · change directData.mixedMaps[102]!.pairNumbers[24]! = 2031
    rw [mixed_numbers_code102]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (30,21) 0 2 6 4 102
      masks030 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[102]!.signs[24]! = (-1)
    rw [mixed_signs_code102]
    decide
  · exact Or.inr rfl

theorem mixed_row_code102_index025 :
    MixedNaturalRow directData (102 : Fin 256) 25 := by
  apply mixed_natural_row_of_queries directData 102 25 2361 (35,16) (-1)
  · change directData.mixedMaps[102]!.pairNumbers[25]! = 2361
    rw [mixed_numbers_code102]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (35,16) 4 6 2 0 102
      masks035 masks016 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[102]!.signs[25]! = (-1)
    rw [mixed_signs_code102]
    decide
  · exact Or.inr rfl

theorem mixed_row_code102_index026 :
    MixedNaturalRow directData (102 : Fin 256) 26 := by
  apply mixed_natural_row_of_queries directData 102 26 2300 (34,22) 1
  · change directData.mixedMaps[102]!.pairNumbers[26]! = 2300
    rw [mixed_numbers_code102]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (34,22) 4 2 2 4 102
      masks034 masks022 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[102]!.signs[26]! = 1
    rw [mixed_signs_code102]
    decide
  · exact Or.inl rfl

theorem mixed_row_code102_index027 :
    MixedNaturalRow directData (102 : Fin 256) 27 := by
  apply mixed_natural_row_of_queries directData 102 27 2432 (36,20) 1
  · change directData.mixedMaps[102]!.pairNumbers[27]! = 2432
    rw [mixed_numbers_code102]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (36,20) 0 6 6 0 102
      masks036 masks020 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[102]!.signs[27]! = 1
    rw [mixed_signs_code102]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code102 :
    ∀ i : Fin ((mixedCoordinates directData).gram 102).dimension,
      MixedRowSound directData (102 : Fin 256) i := by
  apply mixed_rows_of_natural directData 102 28 mixed_dimension_code102
  intro j
  fin_cases j
  · exact mixed_row_code102_index000
  · exact mixed_row_code102_index001
  · exact mixed_row_code102_index002
  · exact mixed_row_code102_index003
  · exact mixed_row_code102_index004
  · exact mixed_row_code102_index005
  · exact mixed_row_code102_index006
  · exact mixed_row_code102_index007
  · exact mixed_row_code102_index008
  · exact mixed_row_code102_index009
  · exact mixed_row_code102_index010
  · exact mixed_row_code102_index011
  · exact mixed_row_code102_index012
  · exact mixed_row_code102_index013
  · exact mixed_row_code102_index014
  · exact mixed_row_code102_index015
  · exact mixed_row_code102_index016
  · exact mixed_row_code102_index017
  · exact mixed_row_code102_index018
  · exact mixed_row_code102_index019
  · exact mixed_row_code102_index020
  · exact mixed_row_code102_index021
  · exact mixed_row_code102_index022
  · exact mixed_row_code102_index023
  · exact mixed_row_code102_index024
  · exact mixed_row_code102_index025
  · exact mixed_row_code102_index026
  · exact mixed_row_code102_index027

end PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data
