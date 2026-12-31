/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/HoloCode102/Rows000To013
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code102 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/HoloCode102/Rows000To013.holo_rows_code102
   digest: Exact holo_rows_code102 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes096Data.Code102Facts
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
