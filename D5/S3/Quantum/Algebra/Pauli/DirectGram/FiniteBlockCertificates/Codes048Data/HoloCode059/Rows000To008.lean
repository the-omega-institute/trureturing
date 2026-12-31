/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/HoloCode059/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code059 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/HoloCode059/Rows000To008.holo_rows_code059
   digest: Exact holo_rows_code059 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes048Data.Code059Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code059_index000 :
    HoloNaturalRow directData (59 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 59 0 121 (sortPair 1 55) 1
  · change directData.holoMaps[59]!.pairNumbers[0]! = 121
    rw [holo_numbers_code059]
    decide
  · exact row_decode_of_list_query directData 121 (sortPair 1 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 55) 8 0 3 3 59
      masks001 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[59]!.signs[0]! = 1
    rw [holo_signs_code059]
    decide
  · exact Or.inl rfl

theorem holo_row_code059_index001 :
    HoloNaturalRow directData (59 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 59 1 1313 (sortPair 23 48) 1
  · change directData.holoMaps[59]!.pairNumbers[1]! = 1313
    rw [holo_numbers_code059]
    decide
  · exact row_decode_of_list_query directData 1313 (sortPair 23 48) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 23 48) 2 2 9 1 59
      masks023 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[59]!.signs[1]! = 1
    rw [holo_signs_code059]
    decide
  · exact Or.inl rfl

theorem holo_row_code059_index002 :
    HoloNaturalRow directData (59 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 59 2 1355 (sortPair 24 47) 1
  · change directData.holoMaps[59]!.pairNumbers[2]! = 1355
    rw [holo_numbers_code059]
    decide
  · exact row_decode_of_list_query directData 1355 (sortPair 24 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 24 47) 10 2 1 1 59
      masks024 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[59]!.signs[2]! = 1
    rw [holo_signs_code059]
    decide
  · exact Or.inl rfl

theorem holo_row_code059_index003 :
    HoloNaturalRow directData (59 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 59 3 1400 (sortPair 25 50) 1
  · change directData.holoMaps[59]!.pairNumbers[3]! = 1400
    rw [holo_numbers_code059]
    decide
  · exact row_decode_of_list_query directData 1400 (sortPair 25 50) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 25 50) 10 10 1 9 59
      masks025 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[59]!.signs[3]! = 1
    rw [holo_signs_code059]
    decide
  · exact Or.inl rfl

theorem holo_row_code059_index004 :
    HoloNaturalRow directData (59 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 59 4 1440 (sortPair 26 49) 1
  · change directData.holoMaps[59]!.pairNumbers[4]! = 1440
    rw [holo_numbers_code059]
    decide
  · exact row_decode_of_list_query directData 1440 (sortPair 26 49) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 26 49) 2 10 9 9 59
      masks026 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[59]!.signs[4]! = 1
    rw [holo_signs_code059]
    decide
  · exact Or.inl rfl

theorem holo_row_code059_index005 :
    HoloNaturalRow directData (59 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 59 5 1042 (sortPair 17 56) (-1)
  · change directData.holoMaps[59]!.pairNumbers[5]! = 1042
    rw [holo_numbers_code059]
    decide
  · exact row_decode_of_list_query directData 1042 (sortPair 17 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 17 56) 10 0 1 3 59
      masks017 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[59]!.signs[5]! = (-1)
    rw [holo_signs_code059]
    decide
  · exact Or.inr rfl

theorem holo_row_code059_index006 :
    HoloNaturalRow directData (59 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 59 6 1635 (sortPair 31 54) (-1)
  · change directData.holoMaps[59]!.pairNumbers[6]! = 1635
    rw [holo_numbers_code059]
    decide
  · exact row_decode_of_list_query directData 1635 (sortPair 31 54) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 31 54) 8 2 3 1 59
      masks031 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[59]!.signs[6]! = (-1)
    rw [holo_signs_code059]
    decide
  · exact Or.inr rfl

theorem holo_row_code059_index007 :
    HoloNaturalRow directData (59 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 59 7 1870 (sortPair 38 65) (-1)
  · change directData.holoMaps[59]!.pairNumbers[7]! = 1870
    rw [holo_numbers_code059]
    decide
  · exact row_decode_of_list_query directData 1870 (sortPair 38 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 38 65) 9 0 2 3 59
      masks038 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[59]!.signs[7]! = (-1)
    rw [holo_signs_code059]
    decide
  · exact Or.inr rfl

theorem holo_row_code059_index008 :
    HoloNaturalRow directData (59 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 59 8 2038 (sortPair 45 58) (-1)
  · change directData.holoMaps[59]!.pairNumbers[8]! = 2038
    rw [holo_numbers_code059]
    decide
  · exact row_decode_of_list_query directData 2038 (sortPair 45 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 45 58) 3 2 8 1 59
      masks045 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[59]!.signs[8]! = (-1)
    rw [holo_signs_code059]
    decide
  · exact Or.inr rfl

theorem holo_rows_code059 :
    ∀ i : Fin ((holoCoordinates directData).gram 59).dimension,
      HoloRowSound directData (59 : Fin 256) i := by
  apply holo_rows_of_natural directData 59 9 holo_dimension_code059
  intro j
  fin_cases j
  · exact holo_row_code059_index000
  · exact holo_row_code059_index001
  · exact holo_row_code059_index002
  · exact holo_row_code059_index003
  · exact holo_row_code059_index004
  · exact holo_row_code059_index005
  · exact holo_row_code059_index006
  · exact holo_row_code059_index007
  · exact holo_row_code059_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data
