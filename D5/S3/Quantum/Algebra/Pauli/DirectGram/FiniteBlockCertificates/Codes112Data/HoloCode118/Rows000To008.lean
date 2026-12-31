/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/HoloCode118/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code118 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/HoloCode118/Rows000To008.holo_rows_code118
   digest: Exact holo_rows_code118 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes112Data.Code118Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code118_index000 :
    HoloNaturalRow directData (118 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 118 0 565 (sortPair 8 65) 1
  · change directData.holoMaps[118]!.pairNumbers[0]! = 565
    rw [holo_numbers_code118]
    decide
  · exact row_decode_of_list_query directData 565 (sortPair 8 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 8 65) 4 4 2 3 118
      masks008 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[118]!.signs[0]! = 1
    rw [holo_signs_code118]
    decide
  · exact Or.inl rfl

theorem holo_row_code118_index001 :
    HoloNaturalRow directData (118 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 118 1 1327 (sortPair 23 62) 1
  · change directData.holoMaps[118]!.pairNumbers[1]! = 1327
    rw [holo_numbers_code118]
    decide
  · exact row_decode_of_list_query directData 1327 (sortPair 23 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 23 62) 2 2 4 5 118
      masks023 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[118]!.signs[1]! = 1
    rw [holo_signs_code118]
    decide
  · exact Or.inl rfl

theorem holo_row_code118_index002 :
    HoloNaturalRow directData (118 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 118 2 1527 (sortPair 28 57) 1
  · change directData.holoMaps[118]!.pairNumbers[2]! = 1527
    rw [holo_numbers_code118]
    decide
  · exact row_decode_of_list_query directData 1527 (sortPair 28 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 28 57) 6 6 0 1 118
      masks028 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[118]!.signs[2]! = 1
    rw [holo_signs_code118]
    decide
  · exact Or.inl rfl

theorem holo_row_code118_index003 :
    HoloNaturalRow directData (118 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 118 3 1494 (sortPair 27 63) (-1)
  · change directData.holoMaps[118]!.pairNumbers[3]! = 1494
    rw [holo_numbers_code118]
    decide
  · exact row_decode_of_list_query directData 1494 (sortPair 27 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 27 63) 6 2 0 5 118
      masks027 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[118]!.signs[3]! = (-1)
    rw [holo_signs_code118]
    decide
  · exact Or.inr rfl

theorem holo_row_code118_index004 :
    HoloNaturalRow directData (118 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 118 4 1569 (sortPair 29 61) (-1)
  · change directData.holoMaps[118]!.pairNumbers[4]! = 1569
    rw [holo_numbers_code118]
    decide
  · exact row_decode_of_list_query directData 1569 (sortPair 29 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 29 61) 2 6 4 1 118
      masks029 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[118]!.signs[4]! = (-1)
    rw [holo_signs_code118]
    decide
  · exact Or.inr rfl

theorem holo_row_code118_index005 :
    HoloNaturalRow directData (118 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 118 5 1242 (sortPair 21 66) (-1)
  · change directData.holoMaps[118]!.pairNumbers[5]! = 1242
    rw [holo_numbers_code118]
    decide
  · exact row_decode_of_list_query directData 1242 (sortPair 21 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 21 66) 6 4 0 3 118
      masks021 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[118]!.signs[5]! = (-1)
    rw [holo_signs_code118]
    decide
  · exact Or.inr rfl

theorem holo_row_code118_index006 :
    HoloNaturalRow directData (118 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 118 6 1779 (sortPair 35 64) (-1)
  · change directData.holoMaps[118]!.pairNumbers[6]! = 1779
    rw [holo_numbers_code118]
    decide
  · exact row_decode_of_list_query directData 1779 (sortPair 35 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 35 64) 4 6 2 1 118
      masks035 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[118]!.signs[6]! = (-1)
    rw [holo_signs_code118]
    decide
  · exact Or.inr rfl

theorem holo_row_code118_index007 :
    HoloNaturalRow directData (118 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 118 7 2032 (sortPair 45 52) (-1)
  · change directData.holoMaps[118]!.pairNumbers[7]! = 2032
    rw [holo_numbers_code118]
    decide
  · exact row_decode_of_list_query directData 2032 (sortPair 45 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 45 52) 3 2 5 5 118
      masks045 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[118]!.signs[7]! = (-1)
    rw [holo_signs_code118]
    decide
  · exact Or.inr rfl

theorem holo_row_code118_index008 :
    HoloNaturalRow directData (118 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 118 8 1966 (sortPair 42 55) (-1)
  · change directData.holoMaps[118]!.pairNumbers[8]! = 1966
    rw [holo_numbers_code118]
    decide
  · exact row_decode_of_list_query directData 1966 (sortPair 42 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 42 55) 5 4 3 3 118
      masks042 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[118]!.signs[8]! = (-1)
    rw [holo_signs_code118]
    decide
  · exact Or.inr rfl

theorem holo_rows_code118 :
    ∀ i : Fin ((holoCoordinates directData).gram 118).dimension,
      HoloRowSound directData (118 : Fin 256) i := by
  apply holo_rows_of_natural directData 118 9 holo_dimension_code118
  intro j
  fin_cases j
  · exact holo_row_code118_index000
  · exact holo_row_code118_index001
  · exact holo_row_code118_index002
  · exact holo_row_code118_index003
  · exact holo_row_code118_index004
  · exact holo_row_code118_index005
  · exact holo_row_code118_index006
  · exact holo_row_code118_index007
  · exact holo_row_code118_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data
