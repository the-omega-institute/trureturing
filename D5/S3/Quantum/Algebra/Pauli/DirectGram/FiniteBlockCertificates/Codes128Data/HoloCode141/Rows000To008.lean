/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/HoloCode141/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code141 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/HoloCode141/Rows000To008.holo_rows_code141
   digest: Exact holo_rows_code141 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes128Data.Code141Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code141_index000 :
    HoloNaturalRow directData (141 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 141 0 172 (sortPair 2 41) 1
  · change directData.holoMaps[141]!.pairNumbers[0]! = 172
    rw [holo_numbers_code141]
    decide
  · exact row_decode_of_list_query directData 172 (sortPair 2 41) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 41) 8 8 5 0 141
      masks002 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[141]!.signs[0]! = 1
    rw [holo_signs_code141]
    decide
  · exact Or.inl rfl

theorem holo_row_code141_index001 :
    HoloNaturalRow directData (141 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 141 1 297 (sortPair 4 39) 1
  · change directData.holoMaps[141]!.pairNumbers[1]! = 297
    rw [holo_numbers_code141]
    decide
  · exact row_decode_of_list_query directData 297 (sortPair 4 39) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 39) 4 0 9 8 141
      masks004 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[141]!.signs[1]! = 1
    rw [holo_signs_code141]
    decide
  · exact Or.inl rfl

theorem holo_row_code141_index002 :
    HoloNaturalRow directData (141 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 141 2 418 (sortPair 6 37) 1
  · change directData.holoMaps[141]!.pairNumbers[2]! = 418
    rw [holo_numbers_code141]
    decide
  · exact row_decode_of_list_query directData 418 (sortPair 6 37) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 37) 12 8 1 0 141
      masks006 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[141]!.signs[2]! = 1
    rw [holo_signs_code141]
    decide
  · exact Or.inl rfl

theorem holo_row_code141_index003 :
    HoloNaturalRow directData (141 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 141 3 360 (sortPair 5 40) (-1)
  · change directData.holoMaps[141]!.pairNumbers[3]! = 360
    rw [holo_numbers_code141]
    decide
  · exact row_decode_of_list_query directData 360 (sortPair 5 40) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 40) 12 0 1 8 141
      masks005 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[141]!.signs[3]! = (-1)
    rw [holo_signs_code141]
    decide
  · exact Or.inr rfl

theorem holo_row_code141_index004 :
    HoloNaturalRow directData (141 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 141 4 479 (sortPair 7 38) (-1)
  · change directData.holoMaps[141]!.pairNumbers[4]! = 479
    rw [holo_numbers_code141]
    decide
  · exact row_decode_of_list_query directData 479 (sortPair 7 38) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 38) 4 8 9 0 141
      masks007 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[141]!.signs[4]! = (-1)
    rw [holo_signs_code141]
    decide
  · exact Or.inr rfl

theorem holo_row_code141_index005 :
    HoloNaturalRow directData (141 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 141 5 658 (sortPair 10 43) 1
  · change directData.holoMaps[141]!.pairNumbers[5]! = 658
    rw [holo_numbers_code141]
    decide
  · exact row_decode_of_list_query directData 658 (sortPair 10 43) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 43) 12 12 1 4 141
      masks010 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[141]!.signs[5]! = 1
    rw [holo_signs_code141]
    decide
  · exact Or.inl rfl

theorem holo_row_code141_index006 :
    HoloNaturalRow directData (141 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 141 6 875 (sortPair 14 42) 1
  · change directData.holoMaps[141]!.pairNumbers[6]! = 875
    rw [holo_numbers_code141]
    decide
  · exact row_decode_of_list_query directData 875 (sortPair 14 42) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 42) 8 12 5 4 141
      masks014 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[141]!.signs[6]! = 1
    rw [holo_signs_code141]
    decide
  · exact Or.inl rfl

theorem holo_row_code141_index007 :
    HoloNaturalRow directData (141 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 141 7 2119 (sortPair 49 61) 1
  · change directData.holoMaps[141]!.pairNumbers[7]! = 2119
    rw [holo_numbers_code141]
    decide
  · exact row_decode_of_list_query directData 2119 (sortPair 49 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 49 61) 9 9 4 1 141
      masks049 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[141]!.signs[7]! = 1
    rw [holo_signs_code141]
    decide
  · exact Or.inl rfl

theorem holo_row_code141_index008 :
    HoloNaturalRow directData (141 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 141 8 2150 (sortPair 51 59) 1
  · change directData.holoMaps[141]!.pairNumbers[8]! = 2150
    rw [holo_numbers_code141]
    decide
  · exact row_decode_of_list_query directData 2150 (sortPair 51 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 51 59) 5 1 8 9 141
      masks051 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[141]!.signs[8]! = 1
    rw [holo_signs_code141]
    decide
  · exact Or.inl rfl

theorem holo_rows_code141 :
    ∀ i : Fin ((holoCoordinates directData).gram 141).dimension,
      HoloRowSound directData (141 : Fin 256) i := by
  apply holo_rows_of_natural directData 141 9 holo_dimension_code141
  intro j
  fin_cases j
  · exact holo_row_code141_index000
  · exact holo_row_code141_index001
  · exact holo_row_code141_index002
  · exact holo_row_code141_index003
  · exact holo_row_code141_index004
  · exact holo_row_code141_index005
  · exact holo_row_code141_index006
  · exact holo_row_code141_index007
  · exact holo_row_code141_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data
