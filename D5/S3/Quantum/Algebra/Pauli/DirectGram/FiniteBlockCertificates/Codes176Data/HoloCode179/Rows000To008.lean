/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/HoloCode179/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code179 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/HoloCode179/Rows000To008.holo_rows_code179
   digest: Exact holo_rows_code179 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes176Data.Code179Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code179_index000 :
    HoloNaturalRow directData (179 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 179 0 250 (sortPair 3 55) 1
  · change directData.holoMaps[179]!.pairNumbers[0]! = 250
    rw [holo_numbers_code179]
    decide
  · exact row_decode_of_list_query directData 250 (sortPair 3 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 55) 0 8 3 3 179
      masks003 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[179]!.signs[0]! = 1
    rw [holo_signs_code179]
    decide
  · exact Or.inl rfl

theorem holo_row_code179_index001 :
    HoloNaturalRow directData (179 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 179 1 1315 (sortPair 23 50) 1
  · change directData.holoMaps[179]!.pairNumbers[1]! = 1315
    rw [holo_numbers_code179]
    decide
  · exact row_decode_of_list_query directData 1315 (sortPair 23 50) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 23 50) 2 2 1 9 179
      masks023 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[179]!.signs[1]! = 1
    rw [holo_signs_code179]
    decide
  · exact Or.inl rfl

theorem holo_row_code179_index002 :
    HoloNaturalRow directData (179 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 179 2 1438 (sortPair 26 47) 1
  · change directData.holoMaps[179]!.pairNumbers[2]! = 1438
    rw [holo_numbers_code179]
    decide
  · exact row_decode_of_list_query directData 1438 (sortPair 26 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 26 47) 2 10 1 1 179
      masks026 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[179]!.signs[2]! = 1
    rw [holo_signs_code179]
    decide
  · exact Or.inl rfl

theorem holo_row_code179_index003 :
    HoloNaturalRow directData (179 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 179 3 1398 (sortPair 25 48) (-1)
  · change directData.holoMaps[179]!.pairNumbers[3]! = 1398
    rw [holo_numbers_code179]
    decide
  · exact row_decode_of_list_query directData 1398 (sortPair 25 48) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 25 48) 10 10 9 1 179
      masks025 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[179]!.signs[3]! = (-1)
    rw [holo_signs_code179]
    decide
  · exact Or.inr rfl

theorem holo_row_code179_index004 :
    HoloNaturalRow directData (179 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 179 4 1357 (sortPair 24 49) (-1)
  · change directData.holoMaps[179]!.pairNumbers[4]! = 1357
    rw [holo_numbers_code179]
    decide
  · exact row_decode_of_list_query directData 1357 (sortPair 24 49) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 24 49) 10 2 9 9 179
      masks024 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[179]!.signs[4]! = (-1)
    rw [holo_signs_code179]
    decide
  · exact Or.inr rfl

theorem holo_row_code179_index005 :
    HoloNaturalRow directData (179 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 179 5 1139 (sortPair 19 56) (-1)
  · change directData.holoMaps[179]!.pairNumbers[5]! = 1139
    rw [holo_numbers_code179]
    decide
  · exact row_decode_of_list_query directData 1139 (sortPair 19 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 19 56) 2 8 1 3 179
      masks019 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[179]!.signs[5]! = (-1)
    rw [holo_signs_code179]
    decide
  · exact Or.inr rfl

theorem holo_row_code179_index006 :
    HoloNaturalRow directData (179 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 179 6 1704 (sortPair 33 54) (-1)
  · change directData.holoMaps[179]!.pairNumbers[6]! = 1704
    rw [holo_numbers_code179]
    decide
  · exact row_decode_of_list_query directData 1704 (sortPair 33 54) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 33 54) 0 10 3 1 179
      masks033 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[179]!.signs[6]! = (-1)
    rw [holo_signs_code179]
    decide
  · exact Or.inr rfl

theorem holo_row_code179_index007 :
    HoloNaturalRow directData (179 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 179 7 1925 (sortPair 40 65) (-1)
  · change directData.holoMaps[179]!.pairNumbers[7]! = 1925
    rw [holo_numbers_code179]
    decide
  · exact row_decode_of_list_query directData 1925 (sortPair 40 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 40 65) 1 8 2 3 179
      masks040 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[179]!.signs[7]! = (-1)
    rw [holo_signs_code179]
    decide
  · exact Or.inr rfl

theorem holo_row_code179_index008 :
    HoloNaturalRow directData (179 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 179 8 2040 (sortPair 45 60) (-1)
  · change directData.holoMaps[179]!.pairNumbers[8]! = 2040
    rw [holo_numbers_code179]
    decide
  · exact row_decode_of_list_query directData 2040 (sortPair 45 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 45 60) 3 2 0 9 179
      masks045 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[179]!.signs[8]! = (-1)
    rw [holo_signs_code179]
    decide
  · exact Or.inr rfl

theorem holo_rows_code179 :
    ∀ i : Fin ((holoCoordinates directData).gram 179).dimension,
      HoloRowSound directData (179 : Fin 256) i := by
  apply holo_rows_of_natural directData 179 9 holo_dimension_code179
  intro j
  fin_cases j
  · exact holo_row_code179_index000
  · exact holo_row_code179_index001
  · exact holo_row_code179_index002
  · exact holo_row_code179_index003
  · exact holo_row_code179_index004
  · exact holo_row_code179_index005
  · exact holo_row_code179_index006
  · exact holo_row_code179_index007
  · exact holo_row_code179_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data
