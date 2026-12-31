/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/HoloCode186/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code186 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/HoloCode186/Rows000To008.holo_rows_code186
   digest: Exact holo_rows_code186 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes176Data.Code186Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code186_index000 :
    HoloNaturalRow directData (186 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 186 0 196 (sortPair 2 65) 1
  · change directData.holoMaps[186]!.pairNumbers[0]! = 196
    rw [holo_numbers_code186]
    decide
  · exact row_decode_of_list_query directData 196 (sortPair 2 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 65) 8 8 2 3 186
      masks002 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[186]!.signs[0]! = 1
    rw [holo_signs_code186]
    decide
  · exact Or.inl rfl

theorem holo_row_code186_index001 :
    HoloNaturalRow directData (186 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 186 1 1324 (sortPair 23 59) 1
  · change directData.holoMaps[186]!.pairNumbers[1]! = 1324
    rw [holo_numbers_code186]
    decide
  · exact row_decode_of_list_query directData 1324 (sortPair 23 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 23 59) 2 2 8 9 186
      masks023 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[186]!.signs[1]! = 1
    rw [holo_signs_code186]
    decide
  · exact Or.inl rfl

theorem holo_row_code186_index002 :
    HoloNaturalRow directData (186 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 186 2 1407 (sortPair 25 57) 1
  · change directData.holoMaps[186]!.pairNumbers[2]! = 1407
    rw [holo_numbers_code186]
    decide
  · exact row_decode_of_list_query directData 1407 (sortPair 25 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 25 57) 10 10 0 1 186
      masks025 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[186]!.signs[2]! = 1
    rw [holo_signs_code186]
    decide
  · exact Or.inl rfl

theorem holo_row_code186_index003 :
    HoloNaturalRow directData (186 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 186 3 1368 (sortPair 24 60) (-1)
  · change directData.holoMaps[186]!.pairNumbers[3]! = 1368
    rw [holo_numbers_code186]
    decide
  · exact row_decode_of_list_query directData 1368 (sortPair 24 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 24 60) 10 2 0 9 186
      masks024 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[186]!.signs[3]! = (-1)
    rw [holo_signs_code186]
    decide
  · exact Or.inr rfl

theorem holo_row_code186_index004 :
    HoloNaturalRow directData (186 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 186 4 1449 (sortPair 26 58) (-1)
  · change directData.holoMaps[186]!.pairNumbers[4]! = 1449
    rw [holo_numbers_code186]
    decide
  · exact row_decode_of_list_query directData 1449 (sortPair 26 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 26 58) 2 10 8 1 186
      masks026 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[186]!.signs[4]! = (-1)
    rw [holo_signs_code186]
    decide
  · exact Or.inr rfl

theorem holo_row_code186_index005 :
    HoloNaturalRow directData (186 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 186 5 1101 (sortPair 18 66) (-1)
  · change directData.holoMaps[186]!.pairNumbers[5]! = 1101
    rw [holo_numbers_code186]
    decide
  · exact row_decode_of_list_query directData 1101 (sortPair 18 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 18 66) 10 8 0 3 186
      masks018 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[186]!.signs[5]! = (-1)
    rw [holo_signs_code186]
    decide
  · exact Or.inr rfl

theorem holo_row_code186_index006 :
    HoloNaturalRow directData (186 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 186 6 1680 (sortPair 32 64) (-1)
  · change directData.holoMaps[186]!.pairNumbers[6]! = 1680
    rw [holo_numbers_code186]
    decide
  · exact row_decode_of_list_query directData 1680 (sortPair 32 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 32 64) 8 10 2 1 186
      masks032 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[186]!.signs[6]! = (-1)
    rw [holo_signs_code186]
    decide
  · exact Or.inr rfl

theorem holo_row_code186_index007 :
    HoloNaturalRow directData (186 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 186 7 2029 (sortPair 45 49) (-1)
  · change directData.holoMaps[186]!.pairNumbers[7]! = 2029
    rw [holo_numbers_code186]
    decide
  · exact row_decode_of_list_query directData 2029 (sortPair 45 49) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 45 49) 3 2 9 9 186
      masks045 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[186]!.signs[7]! = (-1)
    rw [holo_signs_code186]
    decide
  · exact Or.inr rfl

theorem holo_row_code186_index008 :
    HoloNaturalRow directData (186 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 186 8 1888 (sortPair 39 55) (-1)
  · change directData.holoMaps[186]!.pairNumbers[8]! = 1888
    rw [holo_numbers_code186]
    decide
  · exact row_decode_of_list_query directData 1888 (sortPair 39 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 39 55) 9 8 3 3 186
      masks039 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[186]!.signs[8]! = (-1)
    rw [holo_signs_code186]
    decide
  · exact Or.inr rfl

theorem holo_rows_code186 :
    ∀ i : Fin ((holoCoordinates directData).gram 186).dimension,
      HoloRowSound directData (186 : Fin 256) i := by
  apply holo_rows_of_natural directData 186 9 holo_dimension_code186
  intro j
  fin_cases j
  · exact holo_row_code186_index000
  · exact holo_row_code186_index001
  · exact holo_row_code186_index002
  · exact holo_row_code186_index003
  · exact holo_row_code186_index004
  · exact holo_row_code186_index005
  · exact holo_row_code186_index006
  · exact holo_row_code186_index007
  · exact holo_row_code186_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data
