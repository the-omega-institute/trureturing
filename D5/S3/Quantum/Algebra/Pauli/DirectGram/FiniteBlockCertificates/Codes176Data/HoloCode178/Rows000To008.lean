/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/HoloCode178/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code178 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/HoloCode178/Rows000To008.holo_rows_code178
   digest: Exact holo_rows_code178 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes176Data.Code178Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code178_index000 :
    HoloNaturalRow directData (178 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 178 0 260 (sortPair 3 65) 1
  · change directData.holoMaps[178]!.pairNumbers[0]! = 260
    rw [holo_numbers_code178]
    decide
  · exact row_decode_of_list_query directData 260 (sortPair 3 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 65) 0 8 2 3 178
      masks003 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[178]!.signs[0]! = 1
    rw [holo_signs_code178]
    decide
  · exact Or.inl rfl

theorem holo_row_code178_index001 :
    HoloNaturalRow directData (178 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 178 1 1325 (sortPair 23 60) 1
  · change directData.holoMaps[178]!.pairNumbers[1]! = 1325
    rw [holo_numbers_code178]
    decide
  · exact row_decode_of_list_query directData 1325 (sortPair 23 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 23 60) 2 2 0 9 178
      masks023 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[178]!.signs[1]! = 1
    rw [holo_signs_code178]
    decide
  · exact Or.inl rfl

theorem holo_row_code178_index002 :
    HoloNaturalRow directData (178 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 178 2 1448 (sortPair 26 57) 1
  · change directData.holoMaps[178]!.pairNumbers[2]! = 1448
    rw [holo_numbers_code178]
    decide
  · exact row_decode_of_list_query directData 1448 (sortPair 26 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 26 57) 2 10 0 1 178
      masks026 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[178]!.signs[2]! = 1
    rw [holo_signs_code178]
    decide
  · exact Or.inl rfl

theorem holo_row_code178_index003 :
    HoloNaturalRow directData (178 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 178 3 1408 (sortPair 25 58) (-1)
  · change directData.holoMaps[178]!.pairNumbers[3]! = 1408
    rw [holo_numbers_code178]
    decide
  · exact row_decode_of_list_query directData 1408 (sortPair 25 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 25 58) 10 10 8 1 178
      masks025 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[178]!.signs[3]! = (-1)
    rw [holo_signs_code178]
    decide
  · exact Or.inr rfl

theorem holo_row_code178_index004 :
    HoloNaturalRow directData (178 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 178 4 1367 (sortPair 24 59) (-1)
  · change directData.holoMaps[178]!.pairNumbers[4]! = 1367
    rw [holo_numbers_code178]
    decide
  · exact row_decode_of_list_query directData 1367 (sortPair 24 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 24 59) 10 2 8 9 178
      masks024 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[178]!.signs[4]! = (-1)
    rw [holo_signs_code178]
    decide
  · exact Or.inr rfl

theorem holo_row_code178_index005 :
    HoloNaturalRow directData (178 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 178 5 1149 (sortPair 19 66) (-1)
  · change directData.holoMaps[178]!.pairNumbers[5]! = 1149
    rw [holo_numbers_code178]
    decide
  · exact row_decode_of_list_query directData 1149 (sortPair 19 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 19 66) 2 8 0 3 178
      masks019 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[178]!.signs[5]! = (-1)
    rw [holo_signs_code178]
    decide
  · exact Or.inr rfl

theorem holo_row_code178_index006 :
    HoloNaturalRow directData (178 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 178 6 1714 (sortPair 33 64) (-1)
  · change directData.holoMaps[178]!.pairNumbers[6]! = 1714
    rw [holo_numbers_code178]
    decide
  · exact row_decode_of_list_query directData 1714 (sortPair 33 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 33 64) 0 10 2 1 178
      masks033 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[178]!.signs[6]! = (-1)
    rw [holo_signs_code178]
    decide
  · exact Or.inr rfl

theorem holo_row_code178_index007 :
    HoloNaturalRow directData (178 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 178 7 2030 (sortPair 45 50) (-1)
  · change directData.holoMaps[178]!.pairNumbers[7]! = 2030
    rw [holo_numbers_code178]
    decide
  · exact row_decode_of_list_query directData 2030 (sortPair 45 50) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 45 50) 3 2 1 9 178
      masks045 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[178]!.signs[7]! = (-1)
    rw [holo_signs_code178]
    decide
  · exact Or.inr rfl

theorem holo_row_code178_index008 :
    HoloNaturalRow directData (178 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 178 8 1915 (sortPair 40 55) (-1)
  · change directData.holoMaps[178]!.pairNumbers[8]! = 1915
    rw [holo_numbers_code178]
    decide
  · exact row_decode_of_list_query directData 1915 (sortPair 40 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 40 55) 1 8 3 3 178
      masks040 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[178]!.signs[8]! = (-1)
    rw [holo_signs_code178]
    decide
  · exact Or.inr rfl

theorem holo_rows_code178 :
    ∀ i : Fin ((holoCoordinates directData).gram 178).dimension,
      HoloRowSound directData (178 : Fin 256) i := by
  apply holo_rows_of_natural directData 178 9 holo_dimension_code178
  intro j
  fin_cases j
  · exact holo_row_code178_index000
  · exact holo_row_code178_index001
  · exact holo_row_code178_index002
  · exact holo_row_code178_index003
  · exact holo_row_code178_index004
  · exact holo_row_code178_index005
  · exact holo_row_code178_index006
  · exact holo_row_code178_index007
  · exact holo_row_code178_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data
