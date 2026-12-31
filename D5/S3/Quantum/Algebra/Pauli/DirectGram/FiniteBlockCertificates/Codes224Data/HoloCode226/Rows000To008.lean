/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/HoloCode226/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code226 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/HoloCode226/Rows000To008.holo_rows_code226
   digest: Exact holo_rows_code226 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes224Data.Code226Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code226_index000 :
    HoloNaturalRow directData (226 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 226 0 224 (sortPair 3 29) 1
  · change directData.holoMaps[226]!.pairNumbers[0]! = 224
    rw [holo_numbers_code226]
    decide
  · exact row_decode_of_list_query directData 224 (sortPair 3 29) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 29) 0 8 2 6 226
      masks003 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[226]!.signs[0]! = 1
    rw [holo_signs_code226]
    decide
  · exact Or.inl rfl

theorem holo_row_code226_index001 :
    HoloNaturalRow directData (226 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 226 1 752 (sortPair 12 26) 1
  · change directData.holoMaps[226]!.pairNumbers[1]! = 752
    rw [holo_numbers_code226]
    decide
  · exact row_decode_of_list_query directData 752 (sortPair 12 26) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 12 26) 0 4 2 10 226
      masks012 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[226]!.signs[1]! = 1
    rw [holo_signs_code226]
    decide
  · exact Or.inl rfl

theorem holo_row_code226_index002 :
    HoloNaturalRow directData (226 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 226 2 908 (sortPair 15 23) 1
  · change directData.holoMaps[226]!.pairNumbers[2]! = 908
    rw [holo_numbers_code226]
    decide
  · exact row_decode_of_list_query directData 908 (sortPair 15 23) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 23) 0 12 2 2 226
      masks015 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[226]!.signs[2]! = 1
    rw [holo_signs_code226]
    decide
  · exact Or.inl rfl

theorem holo_row_code226_index003 :
    HoloNaturalRow directData (226 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 226 3 857 (sortPair 14 24) (-1)
  · change directData.holoMaps[226]!.pairNumbers[3]! = 857
    rw [holo_numbers_code226]
    decide
  · exact row_decode_of_list_query directData 857 (sortPair 14 24) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 24) 8 12 10 2 226
      masks014 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[226]!.signs[3]! = (-1)
    rw [holo_signs_code226]
    decide
  · exact Or.inr rfl

theorem holo_row_code226_index004 :
    HoloNaturalRow directData (226 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 226 4 805 (sortPair 13 25) (-1)
  · change directData.holoMaps[226]!.pairNumbers[4]! = 805
    rw [holo_numbers_code226]
    decide
  · exact row_decode_of_list_query directData 805 (sortPair 13 25) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 13 25) 8 4 10 10 226
      masks013 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[226]!.signs[4]! = (-1)
    rw [holo_signs_code226]
    decide
  · exact Or.inr rfl

theorem holo_row_code226_index005 :
    HoloNaturalRow directData (226 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 226 5 698 (sortPair 11 27) (-1)
  · change directData.holoMaps[226]!.pairNumbers[5]! = 698
    rw [holo_numbers_code226]
    decide
  · exact row_decode_of_list_query directData 698 (sortPair 11 27) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 27) 4 12 6 2 226
      masks011 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[226]!.signs[5]! = (-1)
    rw [holo_signs_code226]
    decide
  · exact Or.inr rfl

theorem holo_row_code226_index006 :
    HoloNaturalRow directData (226 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 226 6 469 (sortPair 7 28) (-1)
  · change directData.holoMaps[226]!.pairNumbers[6]! = 469
    rw [holo_numbers_code226]
    decide
  · exact row_decode_of_list_query directData 469 (sortPair 7 28) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 28) 4 8 6 6 226
      masks007 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[226]!.signs[6]! = (-1)
    rw [holo_signs_code226]
    decide
  · exact Or.inr rfl

theorem holo_row_code226_index007 :
    HoloNaturalRow directData (226 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 226 7 1119 (sortPair 19 36) (-1)
  · change directData.holoMaps[226]!.pairNumbers[7]! = 1119
    rw [holo_numbers_code226]
    decide
  · exact row_decode_of_list_query directData 1119 (sortPair 19 36) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 19 36) 2 8 0 6 226
      masks019 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[226]!.signs[7]! = (-1)
    rw [holo_signs_code226]
    decide
  · exact Or.inr rfl

theorem holo_row_code226_index008 :
    HoloNaturalRow directData (226 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 226 8 1254 (sortPair 22 33) (-1)
  · change directData.holoMaps[226]!.pairNumbers[8]! = 1254
    rw [holo_numbers_code226]
    decide
  · exact row_decode_of_list_query directData 1254 (sortPair 22 33) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 22 33) 2 4 0 10 226
      masks022 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[226]!.signs[8]! = (-1)
    rw [holo_signs_code226]
    decide
  · exact Or.inr rfl

theorem holo_rows_code226 :
    ∀ i : Fin ((holoCoordinates directData).gram 226).dimension,
      HoloRowSound directData (226 : Fin 256) i := by
  apply holo_rows_of_natural directData 226 9 holo_dimension_code226
  intro j
  fin_cases j
  · exact holo_row_code226_index000
  · exact holo_row_code226_index001
  · exact holo_row_code226_index002
  · exact holo_row_code226_index003
  · exact holo_row_code226_index004
  · exact holo_row_code226_index005
  · exact holo_row_code226_index006
  · exact holo_row_code226_index007
  · exact holo_row_code226_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data
