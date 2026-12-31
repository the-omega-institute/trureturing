/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/HoloCode171/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code171 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/HoloCode171/Rows000To008.holo_rows_code171
   digest: Exact holo_rows_code171 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes160Data.Code171Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code171_index000 :
    HoloNaturalRow directData (171 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 171 0 176 (sortPair 2 45) 1
  · change directData.holoMaps[171]!.pairNumbers[0]! = 176
    rw [holo_numbers_code171]
    decide
  · exact row_decode_of_list_query directData 176 (sortPair 2 45) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 45) 8 8 3 2 171
      masks002 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[171]!.signs[0]! = 1
    rw [holo_signs_code171]
    decide
  · exact Or.inl rfl

theorem holo_row_code171_index001 :
    HoloNaturalRow directData (171 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 171 1 1304 (sortPair 23 39) 1
  · change directData.holoMaps[171]!.pairNumbers[1]! = 1304
    rw [holo_numbers_code171]
    decide
  · exact row_decode_of_list_query directData 1304 (sortPair 23 39) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 23 39) 2 2 9 8 171
      masks023 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[171]!.signs[1]! = 1
    rw [holo_signs_code171]
    decide
  · exact Or.inl rfl

theorem holo_row_code171_index002 :
    HoloNaturalRow directData (171 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 171 2 1387 (sortPair 25 37) 1
  · change directData.holoMaps[171]!.pairNumbers[2]! = 1387
    rw [holo_numbers_code171]
    decide
  · exact row_decode_of_list_query directData 1387 (sortPair 25 37) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 25 37) 10 10 1 0 171
      masks025 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[171]!.signs[2]! = 1
    rw [holo_signs_code171]
    decide
  · exact Or.inl rfl

theorem holo_row_code171_index003 :
    HoloNaturalRow directData (171 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 171 3 1348 (sortPair 24 40) (-1)
  · change directData.holoMaps[171]!.pairNumbers[3]! = 1348
    rw [holo_numbers_code171]
    decide
  · exact row_decode_of_list_query directData 1348 (sortPair 24 40) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 24 40) 10 2 1 8 171
      masks024 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[171]!.signs[3]! = (-1)
    rw [holo_signs_code171]
    decide
  · exact Or.inr rfl

theorem holo_row_code171_index004 :
    HoloNaturalRow directData (171 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 171 4 1429 (sortPair 26 38) (-1)
  · change directData.holoMaps[171]!.pairNumbers[4]! = 1429
    rw [holo_numbers_code171]
    decide
  · exact row_decode_of_list_query directData 1429 (sortPair 26 38) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 26 38) 2 10 9 0 171
      masks026 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[171]!.signs[4]! = (-1)
    rw [holo_signs_code171]
    decide
  · exact Or.inr rfl

theorem holo_row_code171_index005 :
    HoloNaturalRow directData (171 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 171 5 1081 (sortPair 18 46) (-1)
  · change directData.holoMaps[171]!.pairNumbers[5]! = 1081
    rw [holo_numbers_code171]
    decide
  · exact row_decode_of_list_query directData 1081 (sortPair 18 46) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 18 46) 10 8 1 2 171
      masks018 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[171]!.signs[5]! = (-1)
    rw [holo_signs_code171]
    decide
  · exact Or.inr rfl

theorem holo_row_code171_index006 :
    HoloNaturalRow directData (171 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 171 6 1660 (sortPair 32 44) (-1)
  · change directData.holoMaps[171]!.pairNumbers[6]! = 1660
    rw [holo_numbers_code171]
    decide
  · exact row_decode_of_list_query directData 1660 (sortPair 32 44) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 32 44) 8 10 3 0 171
      masks032 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[171]!.signs[6]! = (-1)
    rw [holo_signs_code171]
    decide
  · exact Or.inr rfl

theorem holo_row_code171_index007 :
    HoloNaturalRow directData (171 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 171 7 2123 (sortPair 49 65) 1
  · change directData.holoMaps[171]!.pairNumbers[7]! = 2123
    rw [holo_numbers_code171]
    decide
  · exact row_decode_of_list_query directData 2123 (sortPair 49 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 49 65) 9 9 2 3 171
      masks049 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[171]!.signs[7]! = 1
    rw [holo_signs_code171]
    decide
  · exact Or.inl rfl

theorem holo_row_code171_index008 :
    HoloNaturalRow directData (171 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 171 8 2204 (sortPair 55 59) 1
  · change directData.holoMaps[171]!.pairNumbers[8]! = 2204
    rw [holo_numbers_code171]
    decide
  · exact row_decode_of_list_query directData 2204 (sortPair 55 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 55 59) 3 3 8 9 171
      masks055 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[171]!.signs[8]! = 1
    rw [holo_signs_code171]
    decide
  · exact Or.inl rfl

theorem holo_rows_code171 :
    ∀ i : Fin ((holoCoordinates directData).gram 171).dimension,
      HoloRowSound directData (171 : Fin 256) i := by
  apply holo_rows_of_natural directData 171 9 holo_dimension_code171
  intro j
  fin_cases j
  · exact holo_row_code171_index000
  · exact holo_row_code171_index001
  · exact holo_row_code171_index002
  · exact holo_row_code171_index003
  · exact holo_row_code171_index004
  · exact holo_row_code171_index005
  · exact holo_row_code171_index006
  · exact holo_row_code171_index007
  · exact holo_row_code171_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data
