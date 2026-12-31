/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/RowsPart02
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/RowsPart02.holo_row_code098_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes096Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code098_index000 :
    HoloNaturalRow directData (98 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 98 0 29 (sortPair 0 29) 1
  · change directData.holoMaps[98]!.pairNumbers[0]! = 29
    rw [holo_numbers_code098]
    decide
  · exact row_decode_of_list_query directData 29 (sortPair 0 29) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 29) 0 0 2 6 98
      masks000 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[98]!.signs[0]! = 1
    rw [holo_signs_code098]
    decide
  · exact Or.inl rfl

theorem holo_row_code098_index001 :
    HoloNaturalRow directData (98 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 98 1 749 (sortPair 12 23) 1
  · change directData.holoMaps[98]!.pairNumbers[1]! = 749
    rw [holo_numbers_code098]
    decide
  · exact row_decode_of_list_query directData 749 (sortPair 12 23) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 12 23) 0 4 2 2 98
      masks012 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[98]!.signs[1]! = 1
    rw [holo_signs_code098]
    decide
  · exact Or.inl rfl

theorem holo_row_code098_index002 :
    HoloNaturalRow directData (98 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 98 2 804 (sortPair 13 24) 1
  · change directData.holoMaps[98]!.pairNumbers[2]! = 804
    rw [holo_numbers_code098]
    decide
  · exact row_decode_of_list_query directData 804 (sortPair 13 24) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 13 24) 8 4 10 2 98
      masks013 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[98]!.signs[2]! = 1
    rw [holo_signs_code098]
    decide
  · exact Or.inl rfl

theorem holo_row_code098_index003 :
    HoloNaturalRow directData (98 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 98 3 858 (sortPair 14 25) 1
  · change directData.holoMaps[98]!.pairNumbers[3]! = 858
    rw [holo_numbers_code098]
    decide
  · exact row_decode_of_list_query directData 858 (sortPair 14 25) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 25) 8 12 10 10 98
      masks014 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[98]!.signs[3]! = 1
    rw [holo_signs_code098]
    decide
  · exact Or.inl rfl

theorem holo_row_code098_index004 :
    HoloNaturalRow directData (98 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 98 4 911 (sortPair 15 26) 1
  · change directData.holoMaps[98]!.pairNumbers[4]! = 911
    rw [holo_numbers_code098]
    decide
  · exact row_decode_of_list_query directData 911 (sortPair 15 26) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 26) 0 12 2 10 98
      masks015 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[98]!.signs[4]! = 1
    rw [holo_signs_code098]
    decide
  · exact Or.inl rfl

theorem holo_row_code098_index005 :
    HoloNaturalRow directData (98 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 98 5 1980 (sortPair 43 45) 1
  · change directData.holoMaps[98]!.pairNumbers[5]! = 1980
    rw [holo_numbers_code098]
    decide
  · exact row_decode_of_list_query directData 1980 (sortPair 43 45) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 43 45) 1 4 3 2 98
      masks043 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[98]!.signs[5]! = 1
    rw [holo_signs_code098]
    decide
  · exact Or.inl rfl

theorem holo_row_code098_index006 :
    HoloNaturalRow directData (98 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 98 6 2175 (sortPair 53 55) 1
  · change directData.holoMaps[98]!.pairNumbers[6]! = 2175
    rw [holo_numbers_code098]
    decide
  · exact row_decode_of_list_query directData 2175 (sortPair 53 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 53 55) 1 5 3 3 98
      masks053 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[98]!.signs[6]! = 1
    rw [holo_signs_code098]
    decide
  · exact Or.inl rfl

theorem holo_row_code098_index007 :
    HoloNaturalRow directData (98 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 98 7 2270 (sortPair 63 65) 1
  · change directData.holoMaps[98]!.pairNumbers[7]! = 2270
    rw [holo_numbers_code098]
    decide
  · exact row_decode_of_list_query directData 2270 (sortPair 63 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 63 65) 0 5 2 3 98
      masks063 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[98]!.signs[7]! = 1
    rw [holo_signs_code098]
    decide
  · exact Or.inl rfl

theorem holo_row_code098_index008 :
    HoloNaturalRow directData (98 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 98 8 527 (sortPair 8 27) (-1)
  · change directData.holoMaps[98]!.pairNumbers[8]! = 527
    rw [holo_numbers_code098]
    decide
  · exact row_decode_of_list_query directData 527 (sortPair 8 27) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 8 27) 4 4 6 2 98
      masks008 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[98]!.signs[8]! = (-1)
    rw [holo_signs_code098]
    decide
  · exact Or.inr rfl

theorem holo_row_code098_index009 :
    HoloNaturalRow directData (98 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 98 9 286 (sortPair 4 28) (-1)
  · change directData.holoMaps[98]!.pairNumbers[9]! = 286
    rw [holo_numbers_code098]
    decide
  · exact row_decode_of_list_query directData 286 (sortPair 4 28) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 28) 4 0 6 6 98
      masks004 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[98]!.signs[9]! = (-1)
    rw [holo_signs_code098]
    decide
  · exact Or.inr rfl

theorem holo_row_code098_index010 :
    HoloNaturalRow directData (98 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 98 10 972 (sortPair 16 36) (-1)
  · change directData.holoMaps[98]!.pairNumbers[10]! = 972
    rw [holo_numbers_code098]
    decide
  · exact row_decode_of_list_query directData 972 (sortPair 16 36) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 16 36) 2 0 0 6 98
      masks016 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[98]!.signs[10]! = (-1)
    rw [holo_signs_code098]
    decide
  · exact Or.inr rfl

theorem holo_row_code098_index011 :
    HoloNaturalRow directData (98 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 98 11 1251 (sortPair 22 30) (-1)
  · change directData.holoMaps[98]!.pairNumbers[11]! = 1251
    rw [holo_numbers_code098]
    decide
  · exact row_decode_of_list_query directData 1251 (sortPair 22 30) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 22 30) 2 4 0 2 98
      masks022 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[98]!.signs[11]! = (-1)
    rw [holo_signs_code098]
    decide
  · exact Or.inr rfl

theorem holo_row_code098_index012 :
    HoloNaturalRow directData (98 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 98 12 1210 (sortPair 21 34) 1
  · change directData.holoMaps[98]!.pairNumbers[12]! = 1210
    rw [holo_numbers_code098]
    decide
  · exact row_decode_of_list_query directData 1210 (sortPair 21 34) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 21 34) 6 4 4 2 98
      masks021 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[98]!.signs[12]! = 1
    rw [holo_signs_code098]
    decide
  · exact Or.inl rfl

theorem holo_row_code098_index013 :
    HoloNaturalRow directData (98 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 98 13 1165 (sortPair 20 35) 1
  · change directData.holoMaps[98]!.pairNumbers[13]! = 1165
    rw [holo_numbers_code098]
    decide
  · exact row_decode_of_list_query directData 1165 (sortPair 20 35) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 20 35) 6 0 4 6 98
      masks020 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[98]!.signs[13]! = 1
    rw [holo_signs_code098]
    decide
  · exact Or.inl rfl

theorem holo_rows_code098 :
    ∀ i : Fin ((holoCoordinates directData).gram 98).dimension,
      HoloRowSound directData (98 : Fin 256) i := by
  apply holo_rows_of_natural directData 98 14 holo_dimension_code098
  intro j
  fin_cases j
  · exact holo_row_code098_index000
  · exact holo_row_code098_index001
  · exact holo_row_code098_index002
  · exact holo_row_code098_index003
  · exact holo_row_code098_index004
  · exact holo_row_code098_index005
  · exact holo_row_code098_index006
  · exact holo_row_code098_index007
  · exact holo_row_code098_index008
  · exact holo_row_code098_index009
  · exact holo_row_code098_index010
  · exact holo_row_code098_index011
  · exact holo_row_code098_index012
  · exact holo_row_code098_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code098_index000 :
    MixedNaturalRow directData (98 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 98 0 29 (0,29) 1
  · change directData.mixedMaps[98]!.pairNumbers[0]! = 29
    rw [mixed_numbers_code098]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (0,29) 0 0 2 6 98
      masks000 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[98]!.signs[0]! = 1
    rw [mixed_signs_code098]
    decide
  · exact Or.inl rfl

theorem mixed_row_code098_index001 :
    MixedNaturalRow directData (98 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 98 1 827 (12,23) 1
  · change directData.mixedMaps[98]!.pairNumbers[1]! = 827
    rw [mixed_numbers_code098]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (12,23) 0 4 2 2 98
      masks012 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[98]!.signs[1]! = 1
    rw [mixed_signs_code098]
    decide
  · exact Or.inl rfl

theorem mixed_row_code098_index002 :
    MixedNaturalRow directData (98 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 98 2 895 (13,24) 1
  · change directData.mixedMaps[98]!.pairNumbers[2]! = 895
    rw [mixed_numbers_code098]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (13,24) 8 4 10 2 98
      masks013 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[98]!.signs[2]! = 1
    rw [mixed_signs_code098]
    decide
  · exact Or.inl rfl

theorem mixed_row_code098_index003 :
    MixedNaturalRow directData (98 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 98 3 963 (14,25) 1
  · change directData.mixedMaps[98]!.pairNumbers[3]! = 963
    rw [mixed_numbers_code098]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (14,25) 8 12 10 10 98
      masks014 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[98]!.signs[3]! = 1
    rw [mixed_signs_code098]
    decide
  · exact Or.inl rfl

theorem mixed_row_code098_index004 :
    MixedNaturalRow directData (98 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 98 4 1031 (15,26) 1
  · change directData.mixedMaps[98]!.pairNumbers[4]! = 1031
    rw [mixed_numbers_code098]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (15,26) 0 12 2 10 98
      masks015 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[98]!.signs[4]! = 1
    rw [mixed_signs_code098]
    decide
  · exact Or.inl rfl

theorem mixed_row_code098_index005 :
    MixedNaturalRow directData (98 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 98 5 2926 (43,45) 1
  · change directData.mixedMaps[98]!.pairNumbers[5]! = 2926
    rw [mixed_numbers_code098]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (43,45) 1 4 3 2 98
      masks043 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[98]!.signs[5]! = 1
    rw [mixed_signs_code098]
    decide
  · exact Or.inl rfl

theorem mixed_row_code098_index006 :
    MixedNaturalRow directData (98 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 98 6 3606 (53,55) 1
  · change directData.mixedMaps[98]!.pairNumbers[6]! = 3606
    rw [mixed_numbers_code098]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (53,55) 1 5 3 3 98
      masks053 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[98]!.signs[6]! = 1
    rw [mixed_signs_code098]
    decide
  · exact Or.inl rfl

theorem mixed_row_code098_index007 :
    MixedNaturalRow directData (98 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 98 7 4286 (63,65) 1
  · change directData.mixedMaps[98]!.pairNumbers[7]! = 4286
    rw [mixed_numbers_code098]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (63,65) 0 5 2 3 98
      masks063 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[98]!.signs[7]! = 1
    rw [mixed_signs_code098]
    decide
  · exact Or.inl rfl

theorem mixed_row_code098_index008 :
    MixedNaturalRow directData (98 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 98 8 563 (8,27) (-1)
  · change directData.mixedMaps[98]!.pairNumbers[8]! = 563
    rw [mixed_numbers_code098]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (8,27) 4 4 6 2 98
      masks008 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[98]!.signs[8]! = (-1)
    rw [mixed_signs_code098]
    decide
  · exact Or.inr rfl

theorem mixed_row_code098_index009 :
    MixedNaturalRow directData (98 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 98 9 296 (4,28) (-1)
  · change directData.mixedMaps[98]!.pairNumbers[9]! = 296
    rw [mixed_numbers_code098]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (4,28) 4 0 6 6 98
      masks004 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[98]!.signs[9]! = (-1)
    rw [mixed_signs_code098]
    decide
  · exact Or.inr rfl

theorem mixed_row_code098_index010 :
    MixedNaturalRow directData (98 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 98 10 1553 (23,12) 1
  · change directData.mixedMaps[98]!.pairNumbers[10]! = 1553
    rw [mixed_numbers_code098]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (23,12) 2 2 0 4 98
      masks023 masks012 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[98]!.signs[10]! = 1
    rw [mixed_signs_code098]
    decide
  · exact Or.inl rfl

theorem mixed_row_code098_index011 :
    MixedNaturalRow directData (98 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 98 11 1621 (24,13) 1
  · change directData.mixedMaps[98]!.pairNumbers[11]! = 1621
    rw [mixed_numbers_code098]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (24,13) 10 2 8 4 98
      masks024 masks013 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[98]!.signs[11]! = 1
    rw [mixed_signs_code098]
    decide
  · exact Or.inl rfl

theorem mixed_row_code098_index012 :
    MixedNaturalRow directData (98 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 98 12 1689 (25,14) 1
  · change directData.mixedMaps[98]!.pairNumbers[12]! = 1689
    rw [mixed_numbers_code098]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (25,14) 10 10 8 12 98
      masks025 masks014 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[98]!.signs[12]! = 1
    rw [mixed_signs_code098]
    decide
  · exact Or.inl rfl

theorem mixed_row_code098_index013 :
    MixedNaturalRow directData (98 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 98 13 1757 (26,15) 1
  · change directData.mixedMaps[98]!.pairNumbers[13]! = 1757
    rw [mixed_numbers_code098]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (26,15) 2 10 0 12 98
      masks026 masks015 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[98]!.signs[13]! = 1
    rw [mixed_signs_code098]
    decide
  · exact Or.inl rfl

theorem mixed_row_code098_index014 :
    MixedNaturalRow directData (98 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 98 14 3058 (45,43) 1
  · change directData.mixedMaps[98]!.pairNumbers[14]! = 3058
    rw [mixed_numbers_code098]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (45,43) 3 2 1 4 98
      masks045 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[98]!.signs[14]! = 1
    rw [mixed_signs_code098]
    decide
  · exact Or.inl rfl

theorem mixed_row_code098_index015 :
    MixedNaturalRow directData (98 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 98 15 3738 (55,53) 1
  · change directData.mixedMaps[98]!.pairNumbers[15]! = 3738
    rw [mixed_numbers_code098]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (55,53) 3 3 1 5 98
      masks055 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[98]!.signs[15]! = 1
    rw [mixed_signs_code098]
    decide
  · exact Or.inl rfl

theorem mixed_row_code098_index016 :
    MixedNaturalRow directData (98 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 98 16 4418 (65,63) 1
  · change directData.mixedMaps[98]!.pairNumbers[16]! = 4418
    rw [mixed_numbers_code098]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (65,63) 2 3 0 5 98
      masks065 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[98]!.signs[16]! = 1
    rw [mixed_signs_code098]
    decide
  · exact Or.inl rfl

theorem mixed_row_code098_index017 :
    MixedNaturalRow directData (98 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 98 17 1943 (29,0) 1
  · change directData.mixedMaps[98]!.pairNumbers[17]! = 1943
    rw [mixed_numbers_code098]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (29,0) 2 6 0 0 98
      masks029 masks000 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[98]!.signs[17]! = 1
    rw [mixed_signs_code098]
    decide
  · exact Or.inl rfl

theorem mixed_row_code098_index018 :
    MixedNaturalRow directData (98 : Fin 256) 18 := by
  apply mixed_natural_row_of_queries directData 98 18 1880 (28,4) (-1)
  · change directData.mixedMaps[98]!.pairNumbers[18]! = 1880
    rw [mixed_numbers_code098]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (28,4) 6 6 4 0 98
      masks028 masks004 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[98]!.signs[18]! = (-1)
    rw [mixed_signs_code098]
    decide
  · exact Or.inr rfl

theorem mixed_row_code098_index019 :
    MixedNaturalRow directData (98 : Fin 256) 19 := by
  apply mixed_natural_row_of_queries directData 98 19 1817 (27,8) (-1)
  · change directData.mixedMaps[98]!.pairNumbers[19]! = 1817
    rw [mixed_numbers_code098]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (27,8) 6 2 4 4 98
      masks027 masks008 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[98]!.signs[19]! = (-1)
    rw [mixed_signs_code098]
    decide
  · exact Or.inr rfl

theorem mixed_row_code098_index020 :
    MixedNaturalRow directData (98 : Fin 256) 20 := by
  apply mixed_natural_row_of_queries directData 98 20 1108 (16,36) (-1)
  · change directData.mixedMaps[98]!.pairNumbers[20]! = 1108
    rw [mixed_numbers_code098]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (16,36) 2 0 0 6 98
      masks016 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[98]!.signs[20]! = (-1)
    rw [mixed_signs_code098]
    decide
  · exact Or.inr rfl

theorem mixed_row_code098_index021 :
    MixedNaturalRow directData (98 : Fin 256) 21 := by
  apply mixed_natural_row_of_queries directData 98 21 1504 (22,30) (-1)
  · change directData.mixedMaps[98]!.pairNumbers[21]! = 1504
    rw [mixed_numbers_code098]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (22,30) 2 4 0 2 98
      masks022 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[98]!.signs[21]! = (-1)
    rw [mixed_signs_code098]
    decide
  · exact Or.inr rfl

theorem mixed_row_code098_index022 :
    MixedNaturalRow directData (98 : Fin 256) 22 := by
  apply mixed_natural_row_of_queries directData 98 22 1441 (21,34) 1
  · change directData.mixedMaps[98]!.pairNumbers[22]! = 1441
    rw [mixed_numbers_code098]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (21,34) 6 4 4 2 98
      masks021 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[98]!.signs[22]! = 1
    rw [mixed_signs_code098]
    decide
  · exact Or.inl rfl

theorem mixed_row_code098_index023 :
    MixedNaturalRow directData (98 : Fin 256) 23 := by
  apply mixed_natural_row_of_queries directData 98 23 1375 (20,35) 1
  · change directData.mixedMaps[98]!.pairNumbers[23]! = 1375
    rw [mixed_numbers_code098]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (20,35) 6 0 4 6 98
      masks020 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[98]!.signs[23]! = 1
    rw [mixed_signs_code098]
    decide
  · exact Or.inl rfl

theorem mixed_row_code098_index024 :
    MixedNaturalRow directData (98 : Fin 256) 24 := by
  apply mixed_natural_row_of_queries directData 98 24 2032 (30,22) (-1)
  · change directData.mixedMaps[98]!.pairNumbers[24]! = 2032
    rw [mixed_numbers_code098]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (30,22) 0 2 2 4 98
      masks030 masks022 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[98]!.signs[24]! = (-1)
    rw [mixed_signs_code098]
    decide
  · exact Or.inr rfl

theorem mixed_row_code098_index025 :
    MixedNaturalRow directData (98 : Fin 256) 25 := by
  apply mixed_natural_row_of_queries directData 98 25 2428 (36,16) (-1)
  · change directData.mixedMaps[98]!.pairNumbers[25]! = 2428
    rw [mixed_numbers_code098]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (36,16) 0 6 2 0 98
      masks036 masks016 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[98]!.signs[25]! = (-1)
    rw [mixed_signs_code098]
    decide
  · exact Or.inr rfl

theorem mixed_row_code098_index026 :
    MixedNaturalRow directData (98 : Fin 256) 26 := by
  apply mixed_natural_row_of_queries directData 98 26 2365 (35,20) 1
  · change directData.mixedMaps[98]!.pairNumbers[26]! = 2365
    rw [mixed_numbers_code098]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (35,20) 4 6 6 0 98
      masks035 masks020 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[98]!.signs[26]! = 1
    rw [mixed_signs_code098]
    decide
  · exact Or.inl rfl

theorem mixed_row_code098_index027 :
    MixedNaturalRow directData (98 : Fin 256) 27 := by
  apply mixed_natural_row_of_queries directData 98 27 2299 (34,21) 1
  · change directData.mixedMaps[98]!.pairNumbers[27]! = 2299
    rw [mixed_numbers_code098]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (34,21) 4 2 6 4 98
      masks034 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[98]!.signs[27]! = 1
    rw [mixed_signs_code098]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code098 :
    ∀ i : Fin ((mixedCoordinates directData).gram 98).dimension,
      MixedRowSound directData (98 : Fin 256) i := by
  apply mixed_rows_of_natural directData 98 28 mixed_dimension_code098
  intro j
  fin_cases j
  · exact mixed_row_code098_index000
  · exact mixed_row_code098_index001
  · exact mixed_row_code098_index002
  · exact mixed_row_code098_index003
  · exact mixed_row_code098_index004
  · exact mixed_row_code098_index005
  · exact mixed_row_code098_index006
  · exact mixed_row_code098_index007
  · exact mixed_row_code098_index008
  · exact mixed_row_code098_index009
  · exact mixed_row_code098_index010
  · exact mixed_row_code098_index011
  · exact mixed_row_code098_index012
  · exact mixed_row_code098_index013
  · exact mixed_row_code098_index014
  · exact mixed_row_code098_index015
  · exact mixed_row_code098_index016
  · exact mixed_row_code098_index017
  · exact mixed_row_code098_index018
  · exact mixed_row_code098_index019
  · exact mixed_row_code098_index020
  · exact mixed_row_code098_index021
  · exact mixed_row_code098_index022
  · exact mixed_row_code098_index023
  · exact mixed_row_code098_index024
  · exact mixed_row_code098_index025
  · exact mixed_row_code098_index026
  · exact mixed_row_code098_index027

end PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data
