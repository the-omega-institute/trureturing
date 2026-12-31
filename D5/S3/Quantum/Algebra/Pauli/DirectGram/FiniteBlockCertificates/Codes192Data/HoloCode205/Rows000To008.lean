/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/HoloCode205/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code205 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/HoloCode205/Rows000To008.holo_rows_code205
   digest: Exact holo_rows_code205 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes192Data.Code205Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code205_index000 :
    HoloNaturalRow directData (205 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 205 0 173 (sortPair 2 42) 1
  · change directData.holoMaps[205]!.pairNumbers[0]! = 173
    rw [holo_numbers_code205]
    decide
  · exact row_decode_of_list_query directData 173 (sortPair 2 42) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 42) 8 8 5 4 205
      masks002 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[205]!.signs[0]! = 1
    rw [holo_signs_code205]
    decide
  · exact Or.inl rfl

theorem holo_row_code205_index001 :
    HoloNaturalRow directData (205 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 205 1 539 (sortPair 8 39) 1
  · change directData.holoMaps[205]!.pairNumbers[1]! = 539
    rw [holo_numbers_code205]
    decide
  · exact row_decode_of_list_query directData 539 (sortPair 8 39) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 8 39) 4 4 9 8 205
      masks008 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[205]!.signs[1]! = 1
    rw [holo_signs_code205]
    decide
  · exact Or.inl rfl

theorem holo_row_code205_index002 :
    HoloNaturalRow directData (205 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 205 2 652 (sortPair 10 37) 1
  · change directData.holoMaps[205]!.pairNumbers[2]! = 652
    rw [holo_numbers_code205]
    decide
  · exact row_decode_of_list_query directData 652 (sortPair 10 37) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 37) 12 12 1 0 205
      masks010 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[205]!.signs[2]! = 1
    rw [holo_signs_code205]
    decide
  · exact Or.inl rfl

theorem holo_row_code205_index003 :
    HoloNaturalRow directData (205 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 205 3 598 (sortPair 9 40) (-1)
  · change directData.holoMaps[205]!.pairNumbers[3]! = 598
    rw [holo_numbers_code205]
    decide
  · exact row_decode_of_list_query directData 598 (sortPair 9 40) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 9 40) 12 4 1 8 205
      masks009 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[205]!.signs[3]! = (-1)
    rw [holo_signs_code205]
    decide
  · exact Or.inr rfl

theorem holo_row_code205_index004 :
    HoloNaturalRow directData (205 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 205 4 709 (sortPair 11 38) (-1)
  · change directData.holoMaps[205]!.pairNumbers[4]! = 709
    rw [holo_numbers_code205]
    decide
  · exact row_decode_of_list_query directData 709 (sortPair 11 38) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 38) 4 12 9 0 205
      masks011 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[205]!.signs[4]! = (-1)
    rw [holo_signs_code205]
    decide
  · exact Or.inr rfl

theorem holo_row_code205_index005 :
    HoloNaturalRow directData (205 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 205 5 424 (sortPair 6 43) (-1)
  · change directData.holoMaps[205]!.pairNumbers[5]! = 424
    rw [holo_numbers_code205]
    decide
  · exact row_decode_of_list_query directData 424 (sortPair 6 43) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 43) 12 8 1 4 205
      masks006 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[205]!.signs[5]! = (-1)
    rw [holo_signs_code205]
    decide
  · exact Or.inr rfl

theorem holo_row_code205_index006 :
    HoloNaturalRow directData (205 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 205 6 874 (sortPair 14 41) (-1)
  · change directData.holoMaps[205]!.pairNumbers[6]! = 874
    rw [holo_numbers_code205]
    decide
  · exact row_decode_of_list_query directData 874 (sortPair 14 41) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 41) 8 12 5 0 205
      masks014 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[205]!.signs[6]! = (-1)
    rw [holo_signs_code205]
    decide
  · exact Or.inr rfl

theorem holo_row_code205_index007 :
    HoloNaturalRow directData (205 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 205 7 2120 (sortPair 49 62) 1
  · change directData.holoMaps[205]!.pairNumbers[7]! = 2120
    rw [holo_numbers_code205]
    decide
  · exact row_decode_of_list_query directData 2120 (sortPair 49 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 49 62) 9 9 4 5 205
      masks049 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[205]!.signs[7]! = 1
    rw [holo_signs_code205]
    decide
  · exact Or.inl rfl

theorem holo_row_code205_index008 :
    HoloNaturalRow directData (205 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 205 8 2165 (sortPair 52 59) 1
  · change directData.holoMaps[205]!.pairNumbers[8]! = 2165
    rw [holo_numbers_code205]
    decide
  · exact row_decode_of_list_query directData 2165 (sortPair 52 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 52 59) 5 5 8 9 205
      masks052 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[205]!.signs[8]! = 1
    rw [holo_signs_code205]
    decide
  · exact Or.inl rfl

theorem holo_rows_code205 :
    ∀ i : Fin ((holoCoordinates directData).gram 205).dimension,
      HoloRowSound directData (205 : Fin 256) i := by
  apply holo_rows_of_natural directData 205 9 holo_dimension_code205
  intro j
  fin_cases j
  · exact holo_row_code205_index000
  · exact holo_row_code205_index001
  · exact holo_row_code205_index002
  · exact holo_row_code205_index003
  · exact holo_row_code205_index004
  · exact holo_row_code205_index005
  · exact holo_row_code205_index006
  · exact holo_row_code205_index007
  · exact holo_row_code205_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data
