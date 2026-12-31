/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/HoloCode156/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code156 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/HoloCode156/Rows000To008.holo_rows_code156
   digest: Exact holo_rows_code156 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes144Data.Code156Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code156_index000 :
    HoloNaturalRow directData (156 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 156 0 192 (sortPair 2 61) 1
  · change directData.holoMaps[156]!.pairNumbers[0]! = 192
    rw [holo_numbers_code156]
    decide
  · exact row_decode_of_list_query directData 192 (sortPair 2 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 61) 8 8 4 1 156
      masks002 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[156]!.signs[0]! = 1
    rw [holo_signs_code156]
    decide
  · exact Or.inl rfl

theorem holo_row_code156_index001 :
    HoloNaturalRow directData (156 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 156 1 317 (sortPair 4 59) 1
  · change directData.holoMaps[156]!.pairNumbers[1]! = 317
    rw [holo_numbers_code156]
    decide
  · exact row_decode_of_list_query directData 317 (sortPair 4 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 59) 4 0 8 9 156
      masks004 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[156]!.signs[1]! = 1
    rw [holo_signs_code156]
    decide
  · exact Or.inl rfl

theorem holo_row_code156_index002 :
    HoloNaturalRow directData (156 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 156 2 438 (sortPair 6 57) 1
  · change directData.holoMaps[156]!.pairNumbers[2]! = 438
    rw [holo_numbers_code156]
    decide
  · exact row_decode_of_list_query directData 438 (sortPair 6 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 57) 12 8 0 1 156
      masks006 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[156]!.signs[2]! = 1
    rw [holo_signs_code156]
    decide
  · exact Or.inl rfl

theorem holo_row_code156_index003 :
    HoloNaturalRow directData (156 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 156 3 380 (sortPair 5 60) (-1)
  · change directData.holoMaps[156]!.pairNumbers[3]! = 380
    rw [holo_numbers_code156]
    decide
  · exact row_decode_of_list_query directData 380 (sortPair 5 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 60) 12 0 0 9 156
      masks005 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[156]!.signs[3]! = (-1)
    rw [holo_signs_code156]
    decide
  · exact Or.inr rfl

theorem holo_row_code156_index004 :
    HoloNaturalRow directData (156 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 156 4 499 (sortPair 7 58) (-1)
  · change directData.holoMaps[156]!.pairNumbers[4]! = 499
    rw [holo_numbers_code156]
    decide
  · exact row_decode_of_list_query directData 499 (sortPair 7 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 58) 4 8 8 1 156
      masks007 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[156]!.signs[4]! = (-1)
    rw [holo_signs_code156]
    decide
  · exact Or.inr rfl

theorem holo_row_code156_index005 :
    HoloNaturalRow directData (156 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 156 5 678 (sortPair 10 63) 1
  · change directData.holoMaps[156]!.pairNumbers[5]! = 678
    rw [holo_numbers_code156]
    decide
  · exact row_decode_of_list_query directData 678 (sortPair 10 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 63) 12 12 0 5 156
      masks010 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[156]!.signs[5]! = 1
    rw [holo_signs_code156]
    decide
  · exact Or.inl rfl

theorem holo_row_code156_index006 :
    HoloNaturalRow directData (156 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 156 6 895 (sortPair 14 62) 1
  · change directData.holoMaps[156]!.pairNumbers[6]! = 895
    rw [holo_numbers_code156]
    decide
  · exact row_decode_of_list_query directData 895 (sortPair 14 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 62) 8 12 4 5 156
      masks014 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[156]!.signs[6]! = 1
    rw [holo_signs_code156]
    decide
  · exact Or.inl rfl

theorem holo_row_code156_index007 :
    HoloNaturalRow directData (156 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 156 7 1935 (sortPair 41 49) (-1)
  · change directData.holoMaps[156]!.pairNumbers[7]! = 1935
    rw [holo_numbers_code156]
    decide
  · exact row_decode_of_list_query directData 1935 (sortPair 41 49) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 41 49) 5 0 9 9 156
      masks041 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[156]!.signs[7]! = (-1)
    rw [holo_signs_code156]
    decide
  · exact Or.inr rfl

theorem holo_row_code156_index008 :
    HoloNaturalRow directData (156 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 156 8 1884 (sortPair 39 51) (-1)
  · change directData.holoMaps[156]!.pairNumbers[8]! = 1884
    rw [holo_numbers_code156]
    decide
  · exact row_decode_of_list_query directData 1884 (sortPair 39 51) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 39 51) 9 8 5 1 156
      masks039 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[156]!.signs[8]! = (-1)
    rw [holo_signs_code156]
    decide
  · exact Or.inr rfl

theorem holo_rows_code156 :
    ∀ i : Fin ((holoCoordinates directData).gram 156).dimension,
      HoloRowSound directData (156 : Fin 256) i := by
  apply holo_rows_of_natural directData 156 9 holo_dimension_code156
  intro j
  fin_cases j
  · exact holo_row_code156_index000
  · exact holo_row_code156_index001
  · exact holo_row_code156_index002
  · exact holo_row_code156_index003
  · exact holo_row_code156_index004
  · exact holo_row_code156_index005
  · exact holo_row_code156_index006
  · exact holo_row_code156_index007
  · exact holo_row_code156_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data
