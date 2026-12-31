/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/HoloCode058/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code058 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/HoloCode058/Rows000To008.holo_rows_code058
   digest: Exact holo_rows_code058 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes048Data.Code058Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code058_index000 :
    HoloNaturalRow directData (58 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 58 0 131 (sortPair 1 65) 1
  · change directData.holoMaps[58]!.pairNumbers[0]! = 131
    rw [holo_numbers_code058]
    decide
  · exact row_decode_of_list_query directData 131 (sortPair 1 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 65) 8 0 2 3 58
      masks001 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[58]!.signs[0]! = 1
    rw [holo_signs_code058]
    decide
  · exact Or.inl rfl

theorem holo_row_code058_index001 :
    HoloNaturalRow directData (58 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 58 1 1323 (sortPair 23 58) 1
  · change directData.holoMaps[58]!.pairNumbers[1]! = 1323
    rw [holo_numbers_code058]
    decide
  · exact row_decode_of_list_query directData 1323 (sortPair 23 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 23 58) 2 2 8 1 58
      masks023 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[58]!.signs[1]! = 1
    rw [holo_signs_code058]
    decide
  · exact Or.inl rfl

theorem holo_row_code058_index002 :
    HoloNaturalRow directData (58 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 58 2 1365 (sortPair 24 57) 1
  · change directData.holoMaps[58]!.pairNumbers[2]! = 1365
    rw [holo_numbers_code058]
    decide
  · exact row_decode_of_list_query directData 1365 (sortPair 24 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 24 57) 10 2 0 1 58
      masks024 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[58]!.signs[2]! = 1
    rw [holo_signs_code058]
    decide
  · exact Or.inl rfl

theorem holo_row_code058_index003 :
    HoloNaturalRow directData (58 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 58 3 1410 (sortPair 25 60) 1
  · change directData.holoMaps[58]!.pairNumbers[3]! = 1410
    rw [holo_numbers_code058]
    decide
  · exact row_decode_of_list_query directData 1410 (sortPair 25 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 25 60) 10 10 0 9 58
      masks025 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[58]!.signs[3]! = 1
    rw [holo_signs_code058]
    decide
  · exact Or.inl rfl

theorem holo_row_code058_index004 :
    HoloNaturalRow directData (58 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 58 4 1450 (sortPair 26 59) 1
  · change directData.holoMaps[58]!.pairNumbers[4]! = 1450
    rw [holo_numbers_code058]
    decide
  · exact row_decode_of_list_query directData 1450 (sortPair 26 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 26 59) 2 10 8 9 58
      masks026 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[58]!.signs[4]! = 1
    rw [holo_signs_code058]
    decide
  · exact Or.inl rfl

theorem holo_row_code058_index005 :
    HoloNaturalRow directData (58 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 58 5 1052 (sortPair 17 66) (-1)
  · change directData.holoMaps[58]!.pairNumbers[5]! = 1052
    rw [holo_numbers_code058]
    decide
  · exact row_decode_of_list_query directData 1052 (sortPair 17 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 17 66) 10 0 0 3 58
      masks017 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[58]!.signs[5]! = (-1)
    rw [holo_signs_code058]
    decide
  · exact Or.inr rfl

theorem holo_row_code058_index006 :
    HoloNaturalRow directData (58 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 58 6 1645 (sortPair 31 64) (-1)
  · change directData.holoMaps[58]!.pairNumbers[6]! = 1645
    rw [holo_numbers_code058]
    decide
  · exact row_decode_of_list_query directData 1645 (sortPair 31 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 31 64) 8 2 2 1 58
      masks031 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[58]!.signs[6]! = (-1)
    rw [holo_signs_code058]
    decide
  · exact Or.inr rfl

theorem holo_row_code058_index007 :
    HoloNaturalRow directData (58 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 58 7 2028 (sortPair 45 48) (-1)
  · change directData.holoMaps[58]!.pairNumbers[7]! = 2028
    rw [holo_numbers_code058]
    decide
  · exact row_decode_of_list_query directData 2028 (sortPair 45 48) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 45 48) 3 2 9 1 58
      masks045 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[58]!.signs[7]! = (-1)
    rw [holo_signs_code058]
    decide
  · exact Or.inr rfl

theorem holo_row_code058_index008 :
    HoloNaturalRow directData (58 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 58 8 1860 (sortPair 38 55) (-1)
  · change directData.holoMaps[58]!.pairNumbers[8]! = 1860
    rw [holo_numbers_code058]
    decide
  · exact row_decode_of_list_query directData 1860 (sortPair 38 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 38 55) 9 0 3 3 58
      masks038 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[58]!.signs[8]! = (-1)
    rw [holo_signs_code058]
    decide
  · exact Or.inr rfl

theorem holo_rows_code058 :
    ∀ i : Fin ((holoCoordinates directData).gram 58).dimension,
      HoloRowSound directData (58 : Fin 256) i := by
  apply holo_rows_of_natural directData 58 9 holo_dimension_code058
  intro j
  fin_cases j
  · exact holo_row_code058_index000
  · exact holo_row_code058_index001
  · exact holo_row_code058_index002
  · exact holo_row_code058_index003
  · exact holo_row_code058_index004
  · exact holo_row_code058_index005
  · exact holo_row_code058_index006
  · exact holo_row_code058_index007
  · exact holo_row_code058_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data
