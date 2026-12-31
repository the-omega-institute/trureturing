/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/HoloCode098/Rows000To013
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code098 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/HoloCode098/Rows000To013.holo_rows_code098
   digest: Exact holo_rows_code098 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes096Data.Code098Facts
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
