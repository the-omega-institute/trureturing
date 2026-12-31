/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/HoloCode106/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code106 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/HoloCode106/Rows000To008.holo_rows_code106
   digest: Exact holo_rows_code106 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes096Data.Code106Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code106_index000 :
    HoloNaturalRow directData (106 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 106 0 95 (sortPair 1 29) 1
  · change directData.holoMaps[106]!.pairNumbers[0]! = 95
    rw [holo_numbers_code106]
    decide
  · exact row_decode_of_list_query directData 95 (sortPair 1 29) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 29) 8 0 2 6 106
      masks001 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[106]!.signs[0]! = 1
    rw [holo_signs_code106]
    decide
  · exact Or.inl rfl

theorem holo_row_code106_index001 :
    HoloNaturalRow directData (106 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 106 1 750 (sortPair 12 24) 1
  · change directData.holoMaps[106]!.pairNumbers[1]! = 750
    rw [holo_numbers_code106]
    decide
  · exact row_decode_of_list_query directData 750 (sortPair 12 24) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 12 24) 0 4 10 2 106
      masks012 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[106]!.signs[1]! = 1
    rw [holo_signs_code106]
    decide
  · exact Or.inl rfl

theorem holo_row_code106_index002 :
    HoloNaturalRow directData (106 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 106 2 803 (sortPair 13 23) 1
  · change directData.holoMaps[106]!.pairNumbers[2]! = 803
    rw [holo_numbers_code106]
    decide
  · exact row_decode_of_list_query directData 803 (sortPair 13 23) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 13 23) 8 4 2 2 106
      masks013 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[106]!.signs[2]! = 1
    rw [holo_signs_code106]
    decide
  · exact Or.inl rfl

theorem holo_row_code106_index003 :
    HoloNaturalRow directData (106 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 106 3 859 (sortPair 14 26) 1
  · change directData.holoMaps[106]!.pairNumbers[3]! = 859
    rw [holo_numbers_code106]
    decide
  · exact row_decode_of_list_query directData 859 (sortPair 14 26) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 26) 8 12 2 10 106
      masks014 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[106]!.signs[3]! = 1
    rw [holo_signs_code106]
    decide
  · exact Or.inl rfl

theorem holo_row_code106_index004 :
    HoloNaturalRow directData (106 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 106 4 910 (sortPair 15 25) 1
  · change directData.holoMaps[106]!.pairNumbers[4]! = 910
    rw [holo_numbers_code106]
    decide
  · exact row_decode_of_list_query directData 910 (sortPair 15 25) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 25) 0 12 10 10 106
      masks015 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[106]!.signs[4]! = 1
    rw [holo_signs_code106]
    decide
  · exact Or.inl rfl

theorem holo_row_code106_index005 :
    HoloNaturalRow directData (106 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 106 5 585 (sortPair 9 27) (-1)
  · change directData.holoMaps[106]!.pairNumbers[5]! = 585
    rw [holo_numbers_code106]
    decide
  · exact row_decode_of_list_query directData 585 (sortPair 9 27) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 9 27) 12 4 6 2 106
      masks009 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[106]!.signs[5]! = (-1)
    rw [holo_signs_code106]
    decide
  · exact Or.inr rfl

theorem holo_row_code106_index006 :
    HoloNaturalRow directData (106 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 106 6 348 (sortPair 5 28) (-1)
  · change directData.holoMaps[106]!.pairNumbers[6]! = 348
    rw [holo_numbers_code106]
    decide
  · exact row_decode_of_list_query directData 348 (sortPair 5 28) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 28) 12 0 6 6 106
      masks005 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[106]!.signs[6]! = (-1)
    rw [holo_signs_code106]
    decide
  · exact Or.inr rfl

theorem holo_row_code106_index007 :
    HoloNaturalRow directData (106 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 106 7 1022 (sortPair 17 36) (-1)
  · change directData.holoMaps[106]!.pairNumbers[7]! = 1022
    rw [holo_numbers_code106]
    decide
  · exact row_decode_of_list_query directData 1022 (sortPair 17 36) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 17 36) 10 0 0 6 106
      masks017 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[106]!.signs[7]! = (-1)
    rw [holo_signs_code106]
    decide
  · exact Or.inr rfl

theorem holo_row_code106_index008 :
    HoloNaturalRow directData (106 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 106 8 1252 (sortPair 22 31) (-1)
  · change directData.holoMaps[106]!.pairNumbers[8]! = 1252
    rw [holo_numbers_code106]
    decide
  · exact row_decode_of_list_query directData 1252 (sortPair 22 31) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 22 31) 2 4 8 2 106
      masks022 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[106]!.signs[8]! = (-1)
    rw [holo_signs_code106]
    decide
  · exact Or.inr rfl

theorem holo_rows_code106 :
    ∀ i : Fin ((holoCoordinates directData).gram 106).dimension,
      HoloRowSound directData (106 : Fin 256) i := by
  apply holo_rows_of_natural directData 106 9 holo_dimension_code106
  intro j
  fin_cases j
  · exact holo_row_code106_index000
  · exact holo_row_code106_index001
  · exact holo_row_code106_index002
  · exact holo_row_code106_index003
  · exact holo_row_code106_index004
  · exact holo_row_code106_index005
  · exact holo_row_code106_index006
  · exact holo_row_code106_index007
  · exact holo_row_code106_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data
