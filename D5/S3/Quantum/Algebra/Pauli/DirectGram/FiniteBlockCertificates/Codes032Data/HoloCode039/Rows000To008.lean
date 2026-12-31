/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/HoloCode039/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code039 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/HoloCode039/Rows000To008.holo_rows_code039
   digest: Exact holo_rows_code039 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes032Data.Code039Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code039_index000 :
    HoloNaturalRow directData (39 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 39 0 303 (sortPair 4 45) 1
  · change directData.holoMaps[39]!.pairNumbers[0]! = 303
    rw [holo_numbers_code039]
    decide
  · exact row_decode_of_list_query directData 303 (sortPair 4 45) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 45) 4 0 3 2 39
      masks004 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[39]!.signs[0]! = 1
    rw [holo_signs_code039]
    decide
  · exact Or.inl rfl

theorem holo_row_code039_index001 :
    HoloNaturalRow directData (39 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 39 1 1306 (sortPair 23 41) 1
  · change directData.holoMaps[39]!.pairNumbers[1]! = 1306
    rw [holo_numbers_code039]
    decide
  · exact row_decode_of_list_query directData 1306 (sortPair 23 41) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 23 41) 2 2 5 0 39
      masks023 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[39]!.signs[1]! = 1
    rw [holo_signs_code039]
    decide
  · exact Or.inl rfl

theorem holo_row_code039_index002 :
    HoloNaturalRow directData (39 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 39 2 1468 (sortPair 27 37) 1
  · change directData.holoMaps[39]!.pairNumbers[2]! = 1468
    rw [holo_numbers_code039]
    decide
  · exact row_decode_of_list_query directData 1468 (sortPair 27 37) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 27 37) 6 2 1 0 39
      masks027 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[39]!.signs[2]! = 1
    rw [holo_signs_code039]
    decide
  · exact Or.inl rfl

theorem holo_row_code039_index003 :
    HoloNaturalRow directData (39 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 39 3 1513 (sortPair 28 43) 1
  · change directData.holoMaps[39]!.pairNumbers[3]! = 1513
    rw [holo_numbers_code039]
    decide
  · exact row_decode_of_list_query directData 1513 (sortPair 28 43) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 28 43) 6 6 1 4 39
      masks028 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[39]!.signs[3]! = 1
    rw [holo_signs_code039]
    decide
  · exact Or.inl rfl

theorem holo_row_code039_index004 :
    HoloNaturalRow directData (39 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 39 4 1550 (sortPair 29 42) 1
  · change directData.holoMaps[39]!.pairNumbers[4]! = 1550
    rw [holo_numbers_code039]
    decide
  · exact row_decode_of_list_query directData 1550 (sortPair 29 42) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 29 42) 2 6 5 4 39
      masks029 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[39]!.signs[4]! = 1
    rw [holo_signs_code039]
    decide
  · exact Or.inl rfl

theorem holo_row_code039_index005 :
    HoloNaturalRow directData (39 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 39 5 1176 (sortPair 20 46) (-1)
  · change directData.holoMaps[39]!.pairNumbers[5]! = 1176
    rw [holo_numbers_code039]
    decide
  · exact row_decode_of_list_query directData 1176 (sortPair 20 46) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 20 46) 6 0 1 2 39
      masks020 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[39]!.signs[5]! = (-1)
    rw [holo_signs_code039]
    decide
  · exact Or.inr rfl

theorem holo_row_code039_index006 :
    HoloNaturalRow directData (39 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 39 6 1727 (sortPair 34 44) (-1)
  · change directData.holoMaps[39]!.pairNumbers[6]! = 1727
    rw [holo_numbers_code039]
    decide
  · exact row_decode_of_list_query directData 1727 (sortPair 34 44) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 34 44) 4 2 3 0 39
      masks034 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[39]!.signs[6]! = (-1)
    rw [holo_signs_code039]
    decide
  · exact Or.inr rfl

theorem holo_row_code039_index007 :
    HoloNaturalRow directData (39 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 39 7 2156 (sortPair 51 65) 1
  · change directData.holoMaps[39]!.pairNumbers[7]! = 2156
    rw [holo_numbers_code039]
    decide
  · exact row_decode_of_list_query directData 2156 (sortPair 51 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 51 65) 5 1 2 3 39
      masks051 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[39]!.signs[7]! = 1
    rw [holo_signs_code039]
    decide
  · exact Or.inl rfl

theorem holo_row_code039_index008 :
    HoloNaturalRow directData (39 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 39 8 2206 (sortPair 55 61) 1
  · change directData.holoMaps[39]!.pairNumbers[8]! = 2206
    rw [holo_numbers_code039]
    decide
  · exact row_decode_of_list_query directData 2206 (sortPair 55 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 55 61) 3 3 4 1 39
      masks055 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[39]!.signs[8]! = 1
    rw [holo_signs_code039]
    decide
  · exact Or.inl rfl

theorem holo_rows_code039 :
    ∀ i : Fin ((holoCoordinates directData).gram 39).dimension,
      HoloRowSound directData (39 : Fin 256) i := by
  apply holo_rows_of_natural directData 39 9 holo_dimension_code039
  intro j
  fin_cases j
  · exact holo_row_code039_index000
  · exact holo_row_code039_index001
  · exact holo_row_code039_index002
  · exact holo_row_code039_index003
  · exact holo_row_code039_index004
  · exact holo_row_code039_index005
  · exact holo_row_code039_index006
  · exact holo_row_code039_index007
  · exact holo_row_code039_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data
