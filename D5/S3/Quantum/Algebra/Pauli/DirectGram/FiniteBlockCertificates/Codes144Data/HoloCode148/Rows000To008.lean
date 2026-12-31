/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/HoloCode148/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code148 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/HoloCode148/Rows000To008.holo_rows_code148
   digest: Exact holo_rows_code148 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes144Data.Code148Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code148_index000 :
    HoloNaturalRow directData (148 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 148 0 256 (sortPair 3 61) 1
  · change directData.holoMaps[148]!.pairNumbers[0]! = 256
    rw [holo_numbers_code148]
    decide
  · exact row_decode_of_list_query directData 256 (sortPair 3 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 61) 0 8 4 1 148
      masks003 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[148]!.signs[0]! = 1
    rw [holo_signs_code148]
    decide
  · exact Or.inl rfl

theorem holo_row_code148_index001 :
    HoloNaturalRow directData (148 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 148 1 318 (sortPair 4 60) 1
  · change directData.holoMaps[148]!.pairNumbers[1]! = 318
    rw [holo_numbers_code148]
    decide
  · exact row_decode_of_list_query directData 318 (sortPair 4 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 60) 4 0 0 9 148
      masks004 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[148]!.signs[1]! = 1
    rw [holo_signs_code148]
    decide
  · exact Or.inl rfl

theorem holo_row_code148_index002 :
    HoloNaturalRow directData (148 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 148 2 498 (sortPair 7 57) 1
  · change directData.holoMaps[148]!.pairNumbers[2]! = 498
    rw [holo_numbers_code148]
    decide
  · exact row_decode_of_list_query directData 498 (sortPair 7 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 57) 4 8 0 1 148
      masks007 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[148]!.signs[2]! = 1
    rw [holo_signs_code148]
    decide
  · exact Or.inl rfl

theorem holo_row_code148_index003 :
    HoloNaturalRow directData (148 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 148 3 439 (sortPair 6 58) (-1)
  · change directData.holoMaps[148]!.pairNumbers[3]! = 439
    rw [holo_numbers_code148]
    decide
  · exact row_decode_of_list_query directData 439 (sortPair 6 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 58) 12 8 8 1 148
      masks006 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[148]!.signs[3]! = (-1)
    rw [holo_signs_code148]
    decide
  · exact Or.inr rfl

theorem holo_row_code148_index004 :
    HoloNaturalRow directData (148 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 148 4 379 (sortPair 5 59) (-1)
  · change directData.holoMaps[148]!.pairNumbers[4]! = 379
    rw [holo_numbers_code148]
    decide
  · exact row_decode_of_list_query directData 379 (sortPair 5 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 59) 12 0 8 9 148
      masks005 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[148]!.signs[4]! = (-1)
    rw [holo_signs_code148]
    decide
  · exact Or.inr rfl

theorem holo_row_code148_index005 :
    HoloNaturalRow directData (148 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 148 5 734 (sortPair 11 63) 1
  · change directData.holoMaps[148]!.pairNumbers[5]! = 734
    rw [holo_numbers_code148]
    decide
  · exact row_decode_of_list_query directData 734 (sortPair 11 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 63) 4 12 0 5 148
      masks011 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[148]!.signs[5]! = 1
    rw [holo_signs_code148]
    decide
  · exact Or.inl rfl

theorem holo_row_code148_index006 :
    HoloNaturalRow directData (148 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 148 6 947 (sortPair 15 62) 1
  · change directData.holoMaps[148]!.pairNumbers[6]! = 947
    rw [holo_numbers_code148]
    decide
  · exact row_decode_of_list_query directData 947 (sortPair 15 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 62) 0 12 4 5 148
      masks015 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[148]!.signs[6]! = 1
    rw [holo_signs_code148]
    decide
  · exact Or.inl rfl

theorem holo_row_code148_index007 :
    HoloNaturalRow directData (148 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 148 7 1936 (sortPair 41 50) (-1)
  · change directData.holoMaps[148]!.pairNumbers[7]! = 1936
    rw [holo_numbers_code148]
    decide
  · exact row_decode_of_list_query directData 1936 (sortPair 41 50) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 41 50) 5 0 1 9 148
      masks041 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[148]!.signs[7]! = (-1)
    rw [holo_signs_code148]
    decide
  · exact Or.inr rfl

theorem holo_row_code148_index008 :
    HoloNaturalRow directData (148 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 148 8 1911 (sortPair 40 51) (-1)
  · change directData.holoMaps[148]!.pairNumbers[8]! = 1911
    rw [holo_numbers_code148]
    decide
  · exact row_decode_of_list_query directData 1911 (sortPair 40 51) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 40 51) 1 8 5 1 148
      masks040 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[148]!.signs[8]! = (-1)
    rw [holo_signs_code148]
    decide
  · exact Or.inr rfl

theorem holo_rows_code148 :
    ∀ i : Fin ((holoCoordinates directData).gram 148).dimension,
      HoloRowSound directData (148 : Fin 256) i := by
  apply holo_rows_of_natural directData 148 9 holo_dimension_code148
  intro j
  fin_cases j
  · exact holo_row_code148_index000
  · exact holo_row_code148_index001
  · exact holo_row_code148_index002
  · exact holo_row_code148_index003
  · exact holo_row_code148_index004
  · exact holo_row_code148_index005
  · exact holo_row_code148_index006
  · exact holo_row_code148_index007
  · exact holo_row_code148_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data
