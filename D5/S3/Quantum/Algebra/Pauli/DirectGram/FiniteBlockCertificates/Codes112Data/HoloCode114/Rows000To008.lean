/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/HoloCode114/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code114 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/HoloCode114/Rows000To008.holo_rows_code114
   digest: Exact holo_rows_code114 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes112Data.Code114Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code114_index000 :
    HoloNaturalRow directData (114 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 114 0 791 (sortPair 12 65) 1
  · change directData.holoMaps[114]!.pairNumbers[0]! = 791
    rw [holo_numbers_code114]
    decide
  · exact row_decode_of_list_query directData 791 (sortPair 12 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 12 65) 0 4 2 3 114
      masks012 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[114]!.signs[0]! = 1
    rw [holo_signs_code114]
    decide
  · exact Or.inl rfl

theorem holo_row_code114_index001 :
    HoloNaturalRow directData (114 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 114 1 1328 (sortPair 23 63) 1
  · change directData.holoMaps[114]!.pairNumbers[1]! = 1328
    rw [holo_numbers_code114]
    decide
  · exact row_decode_of_list_query directData 1328 (sortPair 23 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 23 63) 2 2 0 5 114
      masks023 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[114]!.signs[1]! = 1
    rw [holo_signs_code114]
    decide
  · exact Or.inl rfl

theorem holo_row_code114_index002 :
    HoloNaturalRow directData (114 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 114 2 1565 (sortPair 29 57) 1
  · change directData.holoMaps[114]!.pairNumbers[2]! = 1565
    rw [holo_numbers_code114]
    decide
  · exact row_decode_of_list_query directData 1565 (sortPair 29 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 29 57) 2 6 0 1 114
      masks029 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[114]!.signs[2]! = 1
    rw [holo_signs_code114]
    decide
  · exact Or.inl rfl

theorem holo_row_code114_index003 :
    HoloNaturalRow directData (114 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 114 3 1531 (sortPair 28 61) (-1)
  · change directData.holoMaps[114]!.pairNumbers[3]! = 1531
    rw [holo_numbers_code114]
    decide
  · exact row_decode_of_list_query directData 1531 (sortPair 28 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 28 61) 6 6 4 1 114
      masks028 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[114]!.signs[3]! = (-1)
    rw [holo_signs_code114]
    decide
  · exact Or.inr rfl

theorem holo_row_code114_index004 :
    HoloNaturalRow directData (114 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 114 4 1493 (sortPair 27 62) (-1)
  · change directData.holoMaps[114]!.pairNumbers[4]! = 1493
    rw [holo_numbers_code114]
    decide
  · exact row_decode_of_list_query directData 1493 (sortPair 27 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 27 62) 6 2 4 5 114
      masks027 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[114]!.signs[4]! = (-1)
    rw [holo_signs_code114]
    decide
  · exact Or.inr rfl

theorem holo_row_code114_index005 :
    HoloNaturalRow directData (114 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 114 5 1287 (sortPair 22 66) (-1)
  · change directData.holoMaps[114]!.pairNumbers[5]! = 1287
    rw [holo_numbers_code114]
    decide
  · exact row_decode_of_list_query directData 1287 (sortPair 22 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 22 66) 2 4 0 3 114
      masks022 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[114]!.signs[5]! = (-1)
    rw [holo_signs_code114]
    decide
  · exact Or.inr rfl

theorem holo_row_code114_index006 :
    HoloNaturalRow directData (114 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 114 6 1810 (sortPair 36 64) (-1)
  · change directData.holoMaps[114]!.pairNumbers[6]! = 1810
    rw [holo_numbers_code114]
    decide
  · exact row_decode_of_list_query directData 1810 (sortPair 36 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 36 64) 0 6 2 1 114
      masks036 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[114]!.signs[6]! = (-1)
    rw [holo_signs_code114]
    decide
  · exact Or.inr rfl

theorem holo_row_code114_index007 :
    HoloNaturalRow directData (114 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 114 7 2033 (sortPair 45 53) (-1)
  · change directData.holoMaps[114]!.pairNumbers[7]! = 2033
    rw [holo_numbers_code114]
    decide
  · exact row_decode_of_list_query directData 2033 (sortPair 45 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 45 53) 3 2 1 5 114
      masks045 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[114]!.signs[7]! = (-1)
    rw [holo_signs_code114]
    decide
  · exact Or.inr rfl

theorem holo_row_code114_index008 :
    HoloNaturalRow directData (114 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 114 8 1990 (sortPair 43 55) (-1)
  · change directData.holoMaps[114]!.pairNumbers[8]! = 1990
    rw [holo_numbers_code114]
    decide
  · exact row_decode_of_list_query directData 1990 (sortPair 43 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 43 55) 1 4 3 3 114
      masks043 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[114]!.signs[8]! = (-1)
    rw [holo_signs_code114]
    decide
  · exact Or.inr rfl

theorem holo_rows_code114 :
    ∀ i : Fin ((holoCoordinates directData).gram 114).dimension,
      HoloRowSound directData (114 : Fin 256) i := by
  apply holo_rows_of_natural directData 114 9 holo_dimension_code114
  intro j
  fin_cases j
  · exact holo_row_code114_index000
  · exact holo_row_code114_index001
  · exact holo_row_code114_index002
  · exact holo_row_code114_index003
  · exact holo_row_code114_index004
  · exact holo_row_code114_index005
  · exact holo_row_code114_index006
  · exact holo_row_code114_index007
  · exact holo_row_code114_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data
