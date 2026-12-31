/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/HoloCode110/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code110 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/HoloCode110/Rows000To008.holo_rows_code110
   digest: Exact holo_rows_code110 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes096Data.Code110Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code110_index000 :
    HoloNaturalRow directData (110 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 110 0 94 (sortPair 1 28) 1
  · change directData.holoMaps[110]!.pairNumbers[0]! = 94
    rw [holo_numbers_code110]
    decide
  · exact row_decode_of_list_query directData 94 (sortPair 1 28) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 28) 8 0 6 6 110
      masks001 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[110]!.signs[0]! = 1
    rw [holo_signs_code110]
    decide
  · exact Or.inl rfl

theorem holo_row_code110_index001 :
    HoloNaturalRow directData (110 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 110 1 524 (sortPair 8 24) 1
  · change directData.holoMaps[110]!.pairNumbers[1]! = 524
    rw [holo_numbers_code110]
    decide
  · exact row_decode_of_list_query directData 524 (sortPair 8 24) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 8 24) 4 4 10 2 110
      masks008 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[110]!.signs[1]! = 1
    rw [holo_signs_code110]
    decide
  · exact Or.inl rfl

theorem holo_row_code110_index002 :
    HoloNaturalRow directData (110 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 110 2 581 (sortPair 9 23) 1
  · change directData.holoMaps[110]!.pairNumbers[2]! = 581
    rw [holo_numbers_code110]
    decide
  · exact row_decode_of_list_query directData 581 (sortPair 9 23) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 9 23) 12 4 2 2 110
      masks009 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[110]!.signs[2]! = 1
    rw [holo_signs_code110]
    decide
  · exact Or.inl rfl

theorem holo_row_code110_index003 :
    HoloNaturalRow directData (110 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 110 3 641 (sortPair 10 26) 1
  · change directData.holoMaps[110]!.pairNumbers[3]! = 641
    rw [holo_numbers_code110]
    decide
  · exact row_decode_of_list_query directData 641 (sortPair 10 26) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 26) 12 12 2 10 110
      masks010 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[110]!.signs[3]! = 1
    rw [holo_signs_code110]
    decide
  · exact Or.inl rfl

theorem holo_row_code110_index004 :
    HoloNaturalRow directData (110 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 110 4 696 (sortPair 11 25) 1
  · change directData.holoMaps[110]!.pairNumbers[4]! = 696
    rw [holo_numbers_code110]
    decide
  · exact row_decode_of_list_query directData 696 (sortPair 11 25) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 25) 4 12 10 10 110
      masks011 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[110]!.signs[4]! = 1
    rw [holo_signs_code110]
    decide
  · exact Or.inl rfl

theorem holo_row_code110_index005 :
    HoloNaturalRow directData (110 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 110 5 349 (sortPair 5 29) (-1)
  · change directData.holoMaps[110]!.pairNumbers[5]! = 349
    rw [holo_numbers_code110]
    decide
  · exact row_decode_of_list_query directData 349 (sortPair 5 29) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 29) 12 0 2 6 110
      masks005 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[110]!.signs[5]! = (-1)
    rw [holo_signs_code110]
    decide
  · exact Or.inr rfl

theorem holo_row_code110_index006 :
    HoloNaturalRow directData (110 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 110 6 807 (sortPair 13 27) (-1)
  · change directData.holoMaps[110]!.pairNumbers[6]! = 807
    rw [holo_numbers_code110]
    decide
  · exact row_decode_of_list_query directData 807 (sortPair 13 27) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 13 27) 8 4 6 2 110
      masks013 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[110]!.signs[6]! = (-1)
    rw [holo_signs_code110]
    decide
  · exact Or.inr rfl

theorem holo_row_code110_index007 :
    HoloNaturalRow directData (110 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 110 7 1021 (sortPair 17 35) (-1)
  · change directData.holoMaps[110]!.pairNumbers[7]! = 1021
    rw [holo_numbers_code110]
    decide
  · exact row_decode_of_list_query directData 1021 (sortPair 17 35) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 17 35) 10 0 4 6 110
      masks017 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[110]!.signs[7]! = (-1)
    rw [holo_signs_code110]
    decide
  · exact Or.inr rfl

theorem holo_row_code110_index008 :
    HoloNaturalRow directData (110 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 110 8 1207 (sortPair 21 31) (-1)
  · change directData.holoMaps[110]!.pairNumbers[8]! = 1207
    rw [holo_numbers_code110]
    decide
  · exact row_decode_of_list_query directData 1207 (sortPair 21 31) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 21 31) 6 4 8 2 110
      masks021 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[110]!.signs[8]! = (-1)
    rw [holo_signs_code110]
    decide
  · exact Or.inr rfl

theorem holo_rows_code110 :
    ∀ i : Fin ((holoCoordinates directData).gram 110).dimension,
      HoloRowSound directData (110 : Fin 256) i := by
  apply holo_rows_of_natural directData 110 9 holo_dimension_code110
  intro j
  fin_cases j
  · exact holo_row_code110_index000
  · exact holo_row_code110_index001
  · exact holo_row_code110_index002
  · exact holo_row_code110_index003
  · exact holo_row_code110_index004
  · exact holo_row_code110_index005
  · exact holo_row_code110_index006
  · exact holo_row_code110_index007
  · exact holo_row_code110_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data
