/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/HoloCode176/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code176 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/HoloCode176/Rows000To008.holo_rows_code176
   digest: Exact holo_rows_code176 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes176Data.Code176Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code176_index000 :
    HoloNaturalRow directData (176 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 176 0 261 (sortPair 3 66) 1
  · change directData.holoMaps[176]!.pairNumbers[0]! = 261
    rw [holo_numbers_code176]
    decide
  · exact row_decode_of_list_query directData 261 (sortPair 3 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 66) 0 8 0 3 176
      masks003 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[176]!.signs[0]! = 1
    rw [holo_signs_code176]
    decide
  · exact Or.inl rfl

theorem holo_row_code176_index001 :
    HoloNaturalRow directData (176 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 176 1 1605 (sortPair 30 60) 1
  · change directData.holoMaps[176]!.pairNumbers[1]! = 1605
    rw [holo_numbers_code176]
    decide
  · exact row_decode_of_list_query directData 1605 (sortPair 30 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 30 60) 0 2 0 9 176
      masks030 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[176]!.signs[1]! = 1
    rw [holo_signs_code176]
    decide
  · exact Or.inl rfl

theorem holo_row_code176_index002 :
    HoloNaturalRow directData (176 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 176 2 1707 (sortPair 33 57) 1
  · change directData.holoMaps[176]!.pairNumbers[2]! = 1707
    rw [holo_numbers_code176]
    decide
  · exact row_decode_of_list_query directData 1707 (sortPair 33 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 33 57) 0 10 0 1 176
      masks033 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[176]!.signs[2]! = 1
    rw [holo_signs_code176]
    decide
  · exact Or.inl rfl

theorem holo_row_code176_index003 :
    HoloNaturalRow directData (176 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 176 3 1674 (sortPair 32 58) (-1)
  · change directData.holoMaps[176]!.pairNumbers[3]! = 1674
    rw [holo_numbers_code176]
    decide
  · exact row_decode_of_list_query directData 1674 (sortPair 32 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 32 58) 8 10 8 1 176
      masks032 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[176]!.signs[3]! = (-1)
    rw [holo_signs_code176]
    decide
  · exact Or.inr rfl

theorem holo_row_code176_index004 :
    HoloNaturalRow directData (176 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 176 4 1640 (sortPair 31 59) (-1)
  · change directData.holoMaps[176]!.pairNumbers[4]! = 1640
    rw [holo_numbers_code176]
    decide
  · exact row_decode_of_list_query directData 1640 (sortPair 31 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 31 59) 8 2 8 9 176
      masks031 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[176]!.signs[4]! = (-1)
    rw [holo_signs_code176]
    decide
  · exact Or.inr rfl

theorem holo_row_code176_index005 :
    HoloNaturalRow directData (176 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 176 5 1455 (sortPair 26 64) (-1)
  · change directData.holoMaps[176]!.pairNumbers[5]! = 1455
    rw [holo_numbers_code176]
    decide
  · exact row_decode_of_list_query directData 1455 (sortPair 26 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 26 64) 2 10 2 1 176
      masks026 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[176]!.signs[5]! = (-1)
    rw [holo_signs_code176]
    decide
  · exact Or.inr rfl

theorem holo_row_code176_index006 :
    HoloNaturalRow directData (176 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 176 6 1148 (sortPair 19 65) (-1)
  · change directData.holoMaps[176]!.pairNumbers[6]! = 1148
    rw [holo_numbers_code176]
    decide
  · exact row_decode_of_list_query directData 1148 (sortPair 19 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 19 65) 2 8 2 3 176
      masks019 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[176]!.signs[6]! = (-1)
    rw [holo_signs_code176]
    decide
  · exact Or.inr rfl

theorem holo_row_code176_index007 :
    HoloNaturalRow directData (176 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 176 7 2051 (sortPair 46 50) (-1)
  · change directData.holoMaps[176]!.pairNumbers[7]! = 2051
    rw [holo_numbers_code176]
    decide
  · exact row_decode_of_list_query directData 2051 (sortPair 46 50) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 46 50) 1 2 1 9 176
      masks046 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[176]!.signs[7]! = (-1)
    rw [holo_signs_code176]
    decide
  · exact Or.inr rfl

theorem holo_row_code176_index008 :
    HoloNaturalRow directData (176 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 176 8 1916 (sortPair 40 56) (-1)
  · change directData.holoMaps[176]!.pairNumbers[8]! = 1916
    rw [holo_numbers_code176]
    decide
  · exact row_decode_of_list_query directData 1916 (sortPair 40 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 40 56) 1 8 1 3 176
      masks040 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[176]!.signs[8]! = (-1)
    rw [holo_signs_code176]
    decide
  · exact Or.inr rfl

theorem holo_rows_code176 :
    ∀ i : Fin ((holoCoordinates directData).gram 176).dimension,
      HoloRowSound directData (176 : Fin 256) i := by
  apply holo_rows_of_natural directData 176 9 holo_dimension_code176
  intro j
  fin_cases j
  · exact holo_row_code176_index000
  · exact holo_row_code176_index001
  · exact holo_row_code176_index002
  · exact holo_row_code176_index003
  · exact holo_row_code176_index004
  · exact holo_row_code176_index005
  · exact holo_row_code176_index006
  · exact holo_row_code176_index007
  · exact holo_row_code176_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data
