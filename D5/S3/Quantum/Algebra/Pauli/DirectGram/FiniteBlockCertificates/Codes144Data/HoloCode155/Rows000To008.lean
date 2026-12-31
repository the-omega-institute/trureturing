/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/HoloCode155/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code155 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/HoloCode155/Rows000To008.holo_rows_code155
   digest: Exact holo_rows_code155 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes144Data.Code155Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code155_index000 :
    HoloNaturalRow directData (155 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 155 0 185 (sortPair 2 54) 1
  · change directData.holoMaps[155]!.pairNumbers[0]! = 185
    rw [holo_numbers_code155]
    decide
  · exact row_decode_of_list_query directData 185 (sortPair 2 54) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 54) 8 8 3 1 155
      masks002 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[155]!.signs[0]! = 1
    rw [holo_signs_code155]
    decide
  · exact Or.inl rfl

theorem holo_row_code155_index001 :
    HoloNaturalRow directData (155 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 155 1 985 (sortPair 16 49) 1
  · change directData.holoMaps[155]!.pairNumbers[1]! = 985
    rw [holo_numbers_code155]
    decide
  · exact row_decode_of_list_query directData 985 (sortPair 16 49) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 16 49) 2 0 9 9 155
      masks016 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[155]!.signs[1]! = 1
    rw [holo_signs_code155]
    decide
  · exact Or.inl rfl

theorem holo_row_code155_index002 :
    HoloNaturalRow directData (155 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 155 2 1082 (sortPair 18 47) 1
  · change directData.holoMaps[155]!.pairNumbers[2]! = 1082
    rw [holo_numbers_code155]
    decide
  · exact row_decode_of_list_query directData 1082 (sortPair 18 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 18 47) 10 8 1 1 155
      masks018 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[155]!.signs[2]! = 1
    rw [holo_signs_code155]
    decide
  · exact Or.inl rfl

theorem holo_row_code155_index003 :
    HoloNaturalRow directData (155 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 155 3 1036 (sortPair 17 50) (-1)
  · change directData.holoMaps[155]!.pairNumbers[3]! = 1036
    rw [holo_numbers_code155]
    decide
  · exact row_decode_of_list_query directData 1036 (sortPair 17 50) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 17 50) 10 0 1 9 155
      masks017 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[155]!.signs[3]! = (-1)
    rw [holo_signs_code155]
    decide
  · exact Or.inr rfl

theorem holo_row_code155_index004 :
    HoloNaturalRow directData (155 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 155 4 1131 (sortPair 19 48) (-1)
  · change directData.holoMaps[155]!.pairNumbers[4]! = 1131
    rw [holo_numbers_code155]
    decide
  · exact row_decode_of_list_query directData 1131 (sortPair 19 48) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 19 48) 2 8 9 1 155
      masks019 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[155]!.signs[4]! = (-1)
    rw [holo_signs_code155]
    decide
  · exact Or.inr rfl

theorem holo_row_code155_index005 :
    HoloNaturalRow directData (155 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 155 5 1406 (sortPair 25 56) 1
  · change directData.holoMaps[155]!.pairNumbers[5]! = 1406
    rw [holo_numbers_code155]
    decide
  · exact row_decode_of_list_query directData 1406 (sortPair 25 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 25 56) 10 10 1 3 155
      masks025 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[155]!.signs[5]! = 1
    rw [holo_signs_code155]
    decide
  · exact Or.inl rfl

theorem holo_row_code155_index006 :
    HoloNaturalRow directData (155 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 155 6 1671 (sortPair 32 55) 1
  · change directData.holoMaps[155]!.pairNumbers[6]! = 1671
    rw [holo_numbers_code155]
    decide
  · exact row_decode_of_list_query directData 1671 (sortPair 32 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 32 55) 8 10 3 3 155
      masks032 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[155]!.signs[6]! = 1
    rw [holo_signs_code155]
    decide
  · exact Or.inl rfl

theorem holo_row_code155_index007 :
    HoloNaturalRow directData (155 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 155 7 1897 (sortPair 39 64) (-1)
  · change directData.holoMaps[155]!.pairNumbers[7]! = 1897
    rw [holo_numbers_code155]
    decide
  · exact row_decode_of_list_query directData 1897 (sortPair 39 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 39 64) 9 8 2 1 155
      masks039 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[155]!.signs[7]! = (-1)
    rw [holo_signs_code155]
    decide
  · exact Or.inr rfl

theorem holo_row_code155_index008 :
    HoloNaturalRow directData (155 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 155 8 2017 (sortPair 44 59) (-1)
  · change directData.holoMaps[155]!.pairNumbers[8]! = 2017
    rw [holo_numbers_code155]
    decide
  · exact row_decode_of_list_query directData 2017 (sortPair 44 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 44 59) 3 0 8 9 155
      masks044 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[155]!.signs[8]! = (-1)
    rw [holo_signs_code155]
    decide
  · exact Or.inr rfl

theorem holo_rows_code155 :
    ∀ i : Fin ((holoCoordinates directData).gram 155).dimension,
      HoloRowSound directData (155 : Fin 256) i := by
  apply holo_rows_of_natural directData 155 9 holo_dimension_code155
  intro j
  fin_cases j
  · exact holo_row_code155_index000
  · exact holo_row_code155_index001
  · exact holo_row_code155_index002
  · exact holo_row_code155_index003
  · exact holo_row_code155_index004
  · exact holo_row_code155_index005
  · exact holo_row_code155_index006
  · exact holo_row_code155_index007
  · exact holo_row_code155_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data
