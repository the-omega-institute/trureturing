/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/HoloCode154/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code154 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/HoloCode154/Rows000To008.holo_rows_code154
   digest: Exact holo_rows_code154 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes144Data.Code154Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code154_index000 :
    HoloNaturalRow directData (154 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 154 0 195 (sortPair 2 64) 1
  · change directData.holoMaps[154]!.pairNumbers[0]! = 195
    rw [holo_numbers_code154]
    decide
  · exact row_decode_of_list_query directData 195 (sortPair 2 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 64) 8 8 2 1 154
      masks002 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[154]!.signs[0]! = 1
    rw [holo_signs_code154]
    decide
  · exact Or.inl rfl

theorem holo_row_code154_index001 :
    HoloNaturalRow directData (154 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 154 1 995 (sortPair 16 59) 1
  · change directData.holoMaps[154]!.pairNumbers[1]! = 995
    rw [holo_numbers_code154]
    decide
  · exact row_decode_of_list_query directData 995 (sortPair 16 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 16 59) 2 0 8 9 154
      masks016 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[154]!.signs[1]! = 1
    rw [holo_signs_code154]
    decide
  · exact Or.inl rfl

theorem holo_row_code154_index002 :
    HoloNaturalRow directData (154 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 154 2 1092 (sortPair 18 57) 1
  · change directData.holoMaps[154]!.pairNumbers[2]! = 1092
    rw [holo_numbers_code154]
    decide
  · exact row_decode_of_list_query directData 1092 (sortPair 18 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 18 57) 10 8 0 1 154
      masks018 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[154]!.signs[2]! = 1
    rw [holo_signs_code154]
    decide
  · exact Or.inl rfl

theorem holo_row_code154_index003 :
    HoloNaturalRow directData (154 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 154 3 1046 (sortPair 17 60) (-1)
  · change directData.holoMaps[154]!.pairNumbers[3]! = 1046
    rw [holo_numbers_code154]
    decide
  · exact row_decode_of_list_query directData 1046 (sortPair 17 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 17 60) 10 0 0 9 154
      masks017 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[154]!.signs[3]! = (-1)
    rw [holo_signs_code154]
    decide
  · exact Or.inr rfl

theorem holo_row_code154_index004 :
    HoloNaturalRow directData (154 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 154 4 1141 (sortPair 19 58) (-1)
  · change directData.holoMaps[154]!.pairNumbers[4]! = 1141
    rw [holo_numbers_code154]
    decide
  · exact row_decode_of_list_query directData 1141 (sortPair 19 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 19 58) 2 8 8 1 154
      masks019 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[154]!.signs[4]! = (-1)
    rw [holo_signs_code154]
    decide
  · exact Or.inr rfl

theorem holo_row_code154_index005 :
    HoloNaturalRow directData (154 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 154 5 1416 (sortPair 25 66) 1
  · change directData.holoMaps[154]!.pairNumbers[5]! = 1416
    rw [holo_numbers_code154]
    decide
  · exact row_decode_of_list_query directData 1416 (sortPair 25 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 25 66) 10 10 0 3 154
      masks025 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[154]!.signs[5]! = 1
    rw [holo_signs_code154]
    decide
  · exact Or.inl rfl

theorem holo_row_code154_index006 :
    HoloNaturalRow directData (154 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 154 6 1681 (sortPair 32 65) 1
  · change directData.holoMaps[154]!.pairNumbers[6]! = 1681
    rw [holo_numbers_code154]
    decide
  · exact row_decode_of_list_query directData 1681 (sortPair 32 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 32 65) 8 10 2 3 154
      masks032 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[154]!.signs[6]! = 1
    rw [holo_signs_code154]
    decide
  · exact Or.inl rfl

theorem holo_row_code154_index007 :
    HoloNaturalRow directData (154 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 154 7 2007 (sortPair 44 49) (-1)
  · change directData.holoMaps[154]!.pairNumbers[7]! = 2007
    rw [holo_numbers_code154]
    decide
  · exact row_decode_of_list_query directData 2007 (sortPair 44 49) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 44 49) 3 0 9 9 154
      masks044 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[154]!.signs[7]! = (-1)
    rw [holo_signs_code154]
    decide
  · exact Or.inr rfl

theorem holo_row_code154_index008 :
    HoloNaturalRow directData (154 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 154 8 1887 (sortPair 39 54) (-1)
  · change directData.holoMaps[154]!.pairNumbers[8]! = 1887
    rw [holo_numbers_code154]
    decide
  · exact row_decode_of_list_query directData 1887 (sortPair 39 54) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 39 54) 9 8 3 1 154
      masks039 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[154]!.signs[8]! = (-1)
    rw [holo_signs_code154]
    decide
  · exact Or.inr rfl

theorem holo_rows_code154 :
    ∀ i : Fin ((holoCoordinates directData).gram 154).dimension,
      HoloRowSound directData (154 : Fin 256) i := by
  apply holo_rows_of_natural directData 154 9 holo_dimension_code154
  intro j
  fin_cases j
  · exact holo_row_code154_index000
  · exact holo_row_code154_index001
  · exact holo_row_code154_index002
  · exact holo_row_code154_index003
  · exact holo_row_code154_index004
  · exact holo_row_code154_index005
  · exact holo_row_code154_index006
  · exact holo_row_code154_index007
  · exact holo_row_code154_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data
