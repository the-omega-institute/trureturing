/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/HoloCode043/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code043 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/HoloCode043/Rows000To008.holo_rows_code043
   digest: Exact holo_rows_code043 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes032Data.Code043Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code043_index000 :
    HoloNaturalRow directData (43 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 43 0 111 (sortPair 1 45) 1
  · change directData.holoMaps[43]!.pairNumbers[0]! = 111
    rw [holo_numbers_code043]
    decide
  · exact row_decode_of_list_query directData 111 (sortPair 1 45) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 45) 8 0 3 2 43
      masks001 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[43]!.signs[0]! = 1
    rw [holo_signs_code043]
    decide
  · exact Or.inl rfl

theorem holo_row_code043_index001 :
    HoloNaturalRow directData (43 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 43 1 1303 (sortPair 23 38) 1
  · change directData.holoMaps[43]!.pairNumbers[1]! = 1303
    rw [holo_numbers_code043]
    decide
  · exact row_decode_of_list_query directData 1303 (sortPair 23 38) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 23 38) 2 2 9 0 43
      masks023 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[43]!.signs[1]! = 1
    rw [holo_signs_code043]
    decide
  · exact Or.inl rfl

theorem holo_row_code043_index002 :
    HoloNaturalRow directData (43 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 43 2 1345 (sortPair 24 37) 1
  · change directData.holoMaps[43]!.pairNumbers[2]! = 1345
    rw [holo_numbers_code043]
    decide
  · exact row_decode_of_list_query directData 1345 (sortPair 24 37) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 24 37) 10 2 1 0 43
      masks024 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[43]!.signs[2]! = 1
    rw [holo_signs_code043]
    decide
  · exact Or.inl rfl

theorem holo_row_code043_index003 :
    HoloNaturalRow directData (43 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 43 3 1390 (sortPair 25 40) 1
  · change directData.holoMaps[43]!.pairNumbers[3]! = 1390
    rw [holo_numbers_code043]
    decide
  · exact row_decode_of_list_query directData 1390 (sortPair 25 40) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 25 40) 10 10 1 8 43
      masks025 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[43]!.signs[3]! = 1
    rw [holo_signs_code043]
    decide
  · exact Or.inl rfl

theorem holo_row_code043_index004 :
    HoloNaturalRow directData (43 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 43 4 1430 (sortPair 26 39) 1
  · change directData.holoMaps[43]!.pairNumbers[4]! = 1430
    rw [holo_numbers_code043]
    decide
  · exact row_decode_of_list_query directData 1430 (sortPair 26 39) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 26 39) 2 10 9 8 43
      masks026 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[43]!.signs[4]! = 1
    rw [holo_signs_code043]
    decide
  · exact Or.inl rfl

theorem holo_row_code043_index005 :
    HoloNaturalRow directData (43 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 43 5 1032 (sortPair 17 46) (-1)
  · change directData.holoMaps[43]!.pairNumbers[5]! = 1032
    rw [holo_numbers_code043]
    decide
  · exact row_decode_of_list_query directData 1032 (sortPair 17 46) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 17 46) 10 0 1 2 43
      masks017 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[43]!.signs[5]! = (-1)
    rw [holo_signs_code043]
    decide
  · exact Or.inr rfl

theorem holo_row_code043_index006 :
    HoloNaturalRow directData (43 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 43 6 1625 (sortPair 31 44) (-1)
  · change directData.holoMaps[43]!.pairNumbers[6]! = 1625
    rw [holo_numbers_code043]
    decide
  · exact row_decode_of_list_query directData 1625 (sortPair 31 44) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 31 44) 8 2 3 0 43
      masks031 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[43]!.signs[6]! = (-1)
    rw [holo_signs_code043]
    decide
  · exact Or.inr rfl

theorem holo_row_code043_index007 :
    HoloNaturalRow directData (43 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 43 7 2105 (sortPair 48 65) 1
  · change directData.holoMaps[43]!.pairNumbers[7]! = 2105
    rw [holo_numbers_code043]
    decide
  · exact row_decode_of_list_query directData 2105 (sortPair 48 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 48 65) 9 1 2 3 43
      masks048 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[43]!.signs[7]! = 1
    rw [holo_signs_code043]
    decide
  · exact Or.inl rfl

theorem holo_row_code043_index008 :
    HoloNaturalRow directData (43 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 43 8 2203 (sortPair 55 58) 1
  · change directData.holoMaps[43]!.pairNumbers[8]! = 2203
    rw [holo_numbers_code043]
    decide
  · exact row_decode_of_list_query directData 2203 (sortPair 55 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 55 58) 3 3 8 1 43
      masks055 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[43]!.signs[8]! = 1
    rw [holo_signs_code043]
    decide
  · exact Or.inl rfl

theorem holo_rows_code043 :
    ∀ i : Fin ((holoCoordinates directData).gram 43).dimension,
      HoloRowSound directData (43 : Fin 256) i := by
  apply holo_rows_of_natural directData 43 9 holo_dimension_code043
  intro j
  fin_cases j
  · exact holo_row_code043_index000
  · exact holo_row_code043_index001
  · exact holo_row_code043_index002
  · exact holo_row_code043_index003
  · exact holo_row_code043_index004
  · exact holo_row_code043_index005
  · exact holo_row_code043_index006
  · exact holo_row_code043_index007
  · exact holo_row_code043_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data
