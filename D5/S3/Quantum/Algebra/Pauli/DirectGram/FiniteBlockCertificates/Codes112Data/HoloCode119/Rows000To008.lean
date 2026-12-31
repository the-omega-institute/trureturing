/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/HoloCode119/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code119 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/HoloCode119/Rows000To008.holo_rows_code119
   digest: Exact holo_rows_code119 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes112Data.Code119Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code119_index000 :
    HoloNaturalRow directData (119 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 119 0 555 (sortPair 8 55) 1
  · change directData.holoMaps[119]!.pairNumbers[0]! = 555
    rw [holo_numbers_code119]
    decide
  · exact row_decode_of_list_query directData 555 (sortPair 8 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 8 55) 4 4 3 3 119
      masks008 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[119]!.signs[0]! = 1
    rw [holo_signs_code119]
    decide
  · exact Or.inl rfl

theorem holo_row_code119_index001 :
    HoloNaturalRow directData (119 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 119 1 1317 (sortPair 23 52) 1
  · change directData.holoMaps[119]!.pairNumbers[1]! = 1317
    rw [holo_numbers_code119]
    decide
  · exact row_decode_of_list_query directData 1317 (sortPair 23 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 23 52) 2 2 5 5 119
      masks023 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[119]!.signs[1]! = 1
    rw [holo_signs_code119]
    decide
  · exact Or.inl rfl

theorem holo_row_code119_index002 :
    HoloNaturalRow directData (119 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 119 2 1517 (sortPair 28 47) 1
  · change directData.holoMaps[119]!.pairNumbers[2]! = 1517
    rw [holo_numbers_code119]
    decide
  · exact row_decode_of_list_query directData 1517 (sortPair 28 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 28 47) 6 6 1 1 119
      masks028 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[119]!.signs[2]! = 1
    rw [holo_signs_code119]
    decide
  · exact Or.inl rfl

theorem holo_row_code119_index003 :
    HoloNaturalRow directData (119 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 119 3 1484 (sortPair 27 53) (-1)
  · change directData.holoMaps[119]!.pairNumbers[3]! = 1484
    rw [holo_numbers_code119]
    decide
  · exact row_decode_of_list_query directData 1484 (sortPair 27 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 27 53) 6 2 1 5 119
      masks027 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[119]!.signs[3]! = (-1)
    rw [holo_signs_code119]
    decide
  · exact Or.inr rfl

theorem holo_row_code119_index004 :
    HoloNaturalRow directData (119 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 119 4 1559 (sortPair 29 51) (-1)
  · change directData.holoMaps[119]!.pairNumbers[4]! = 1559
    rw [holo_numbers_code119]
    decide
  · exact row_decode_of_list_query directData 1559 (sortPair 29 51) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 29 51) 2 6 5 1 119
      masks029 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[119]!.signs[4]! = (-1)
    rw [holo_signs_code119]
    decide
  · exact Or.inr rfl

theorem holo_row_code119_index005 :
    HoloNaturalRow directData (119 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 119 5 1232 (sortPair 21 56) (-1)
  · change directData.holoMaps[119]!.pairNumbers[5]! = 1232
    rw [holo_numbers_code119]
    decide
  · exact row_decode_of_list_query directData 1232 (sortPair 21 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 21 56) 6 4 1 3 119
      masks021 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[119]!.signs[5]! = (-1)
    rw [holo_signs_code119]
    decide
  · exact Or.inr rfl

theorem holo_row_code119_index006 :
    HoloNaturalRow directData (119 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 119 6 1769 (sortPair 35 54) (-1)
  · change directData.holoMaps[119]!.pairNumbers[6]! = 1769
    rw [holo_numbers_code119]
    decide
  · exact row_decode_of_list_query directData 1769 (sortPair 35 54) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 35 54) 4 6 3 1 119
      masks035 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[119]!.signs[6]! = (-1)
    rw [holo_signs_code119]
    decide
  · exact Or.inr rfl

theorem holo_row_code119_index007 :
    HoloNaturalRow directData (119 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 119 7 1976 (sortPair 42 65) (-1)
  · change directData.holoMaps[119]!.pairNumbers[7]! = 1976
    rw [holo_numbers_code119]
    decide
  · exact row_decode_of_list_query directData 1976 (sortPair 42 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 42 65) 5 4 2 3 119
      masks042 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[119]!.signs[7]! = (-1)
    rw [holo_signs_code119]
    decide
  · exact Or.inr rfl

theorem holo_row_code119_index008 :
    HoloNaturalRow directData (119 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 119 8 2042 (sortPair 45 62) (-1)
  · change directData.holoMaps[119]!.pairNumbers[8]! = 2042
    rw [holo_numbers_code119]
    decide
  · exact row_decode_of_list_query directData 2042 (sortPair 45 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 45 62) 3 2 4 5 119
      masks045 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[119]!.signs[8]! = (-1)
    rw [holo_signs_code119]
    decide
  · exact Or.inr rfl

theorem holo_rows_code119 :
    ∀ i : Fin ((holoCoordinates directData).gram 119).dimension,
      HoloRowSound directData (119 : Fin 256) i := by
  apply holo_rows_of_natural directData 119 9 holo_dimension_code119
  intro j
  fin_cases j
  · exact holo_row_code119_index000
  · exact holo_row_code119_index001
  · exact holo_row_code119_index002
  · exact holo_row_code119_index003
  · exact holo_row_code119_index004
  · exact holo_row_code119_index005
  · exact holo_row_code119_index006
  · exact holo_row_code119_index007
  · exact holo_row_code119_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data
