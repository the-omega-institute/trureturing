/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/HoloCode238/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code238 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/HoloCode238/Rows000To008.holo_rows_code238
   digest: Exact holo_rows_code238 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes224Data.Code238Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code238_index000 :
    HoloNaturalRow directData (238 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 238 0 159 (sortPair 2 28) 1
  · change directData.holoMaps[238]!.pairNumbers[0]! = 159
    rw [holo_numbers_code238]
    decide
  · exact row_decode_of_list_query directData 159 (sortPair 2 28) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 28) 8 8 6 6 238
      masks002 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[238]!.signs[0]! = 1
    rw [holo_signs_code238]
    decide
  · exact Or.inl rfl

theorem holo_row_code238_index001 :
    HoloNaturalRow directData (238 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 238 1 525 (sortPair 8 25) 1
  · change directData.holoMaps[238]!.pairNumbers[1]! = 525
    rw [holo_numbers_code238]
    decide
  · exact row_decode_of_list_query directData 525 (sortPair 8 25) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 8 25) 4 4 10 10 238
      masks008 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[238]!.signs[1]! = 1
    rw [holo_signs_code238]
    decide
  · exact Or.inl rfl

theorem holo_row_code238_index002 :
    HoloNaturalRow directData (238 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 238 2 638 (sortPair 10 23) 1
  · change directData.holoMaps[238]!.pairNumbers[2]! = 638
    rw [holo_numbers_code238]
    decide
  · exact row_decode_of_list_query directData 638 (sortPair 10 23) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 23) 12 12 2 2 238
      masks010 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[238]!.signs[2]! = 1
    rw [holo_signs_code238]
    decide
  · exact Or.inl rfl

theorem holo_row_code238_index003 :
    HoloNaturalRow directData (238 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 238 3 584 (sortPair 9 26) (-1)
  · change directData.holoMaps[238]!.pairNumbers[3]! = 584
    rw [holo_numbers_code238]
    decide
  · exact row_decode_of_list_query directData 584 (sortPair 9 26) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 9 26) 12 4 2 10 238
      masks009 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[238]!.signs[3]! = (-1)
    rw [holo_signs_code238]
    decide
  · exact Or.inr rfl

theorem holo_row_code238_index004 :
    HoloNaturalRow directData (238 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 238 4 695 (sortPair 11 24) (-1)
  · change directData.holoMaps[238]!.pairNumbers[4]! = 695
    rw [holo_numbers_code238]
    decide
  · exact row_decode_of_list_query directData 695 (sortPair 11 24) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 24) 4 12 10 2 238
      masks011 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[238]!.signs[4]! = (-1)
    rw [holo_signs_code238]
    decide
  · exact Or.inr rfl

theorem holo_row_code238_index005 :
    HoloNaturalRow directData (238 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 238 5 410 (sortPair 6 29) (-1)
  · change directData.holoMaps[238]!.pairNumbers[5]! = 410
    rw [holo_numbers_code238]
    decide
  · exact row_decode_of_list_query directData 410 (sortPair 6 29) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 29) 12 8 2 6 238
      masks006 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[238]!.signs[5]! = (-1)
    rw [holo_signs_code238]
    decide
  · exact Or.inr rfl

theorem holo_row_code238_index006 :
    HoloNaturalRow directData (238 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 238 6 860 (sortPair 14 27) (-1)
  · change directData.holoMaps[238]!.pairNumbers[6]! = 860
    rw [holo_numbers_code238]
    decide
  · exact row_decode_of_list_query directData 860 (sortPair 14 27) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 27) 8 12 6 2 238
      masks014 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[238]!.signs[6]! = (-1)
    rw [holo_signs_code238]
    decide
  · exact Or.inr rfl

theorem holo_row_code238_index007 :
    HoloNaturalRow directData (238 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 238 7 1070 (sortPair 18 35) (-1)
  · change directData.holoMaps[238]!.pairNumbers[7]! = 1070
    rw [holo_numbers_code238]
    decide
  · exact row_decode_of_list_query directData 1070 (sortPair 18 35) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 18 35) 10 8 4 6 238
      masks018 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[238]!.signs[7]! = (-1)
    rw [holo_signs_code238]
    decide
  · exact Or.inr rfl

theorem holo_row_code238_index008 :
    HoloNaturalRow directData (238 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 238 8 1208 (sortPair 21 32) (-1)
  · change directData.holoMaps[238]!.pairNumbers[8]! = 1208
    rw [holo_numbers_code238]
    decide
  · exact row_decode_of_list_query directData 1208 (sortPair 21 32) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 21 32) 6 4 8 10 238
      masks021 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[238]!.signs[8]! = (-1)
    rw [holo_signs_code238]
    decide
  · exact Or.inr rfl

theorem holo_rows_code238 :
    ∀ i : Fin ((holoCoordinates directData).gram 238).dimension,
      HoloRowSound directData (238 : Fin 256) i := by
  apply holo_rows_of_natural directData 238 9 holo_dimension_code238
  intro j
  fin_cases j
  · exact holo_row_code238_index000
  · exact holo_row_code238_index001
  · exact holo_row_code238_index002
  · exact holo_row_code238_index003
  · exact holo_row_code238_index004
  · exact holo_row_code238_index005
  · exact holo_row_code238_index006
  · exact holo_row_code238_index007
  · exact holo_row_code238_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data
