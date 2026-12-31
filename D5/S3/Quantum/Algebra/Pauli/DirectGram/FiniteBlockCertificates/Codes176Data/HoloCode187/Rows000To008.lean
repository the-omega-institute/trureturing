/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/HoloCode187/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code187 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/HoloCode187/Rows000To008.holo_rows_code187
   digest: Exact holo_rows_code187 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes176Data.Code187Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code187_index000 :
    HoloNaturalRow directData (187 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 187 0 186 (sortPair 2 55) 1
  · change directData.holoMaps[187]!.pairNumbers[0]! = 186
    rw [holo_numbers_code187]
    decide
  · exact row_decode_of_list_query directData 186 (sortPair 2 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 55) 8 8 3 3 187
      masks002 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[187]!.signs[0]! = 1
    rw [holo_signs_code187]
    decide
  · exact Or.inl rfl

theorem holo_row_code187_index001 :
    HoloNaturalRow directData (187 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 187 1 1314 (sortPair 23 49) 1
  · change directData.holoMaps[187]!.pairNumbers[1]! = 1314
    rw [holo_numbers_code187]
    decide
  · exact row_decode_of_list_query directData 1314 (sortPair 23 49) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 23 49) 2 2 9 9 187
      masks023 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[187]!.signs[1]! = 1
    rw [holo_signs_code187]
    decide
  · exact Or.inl rfl

theorem holo_row_code187_index002 :
    HoloNaturalRow directData (187 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 187 2 1397 (sortPair 25 47) 1
  · change directData.holoMaps[187]!.pairNumbers[2]! = 1397
    rw [holo_numbers_code187]
    decide
  · exact row_decode_of_list_query directData 1397 (sortPair 25 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 25 47) 10 10 1 1 187
      masks025 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[187]!.signs[2]! = 1
    rw [holo_signs_code187]
    decide
  · exact Or.inl rfl

theorem holo_row_code187_index003 :
    HoloNaturalRow directData (187 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 187 3 1358 (sortPair 24 50) (-1)
  · change directData.holoMaps[187]!.pairNumbers[3]! = 1358
    rw [holo_numbers_code187]
    decide
  · exact row_decode_of_list_query directData 1358 (sortPair 24 50) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 24 50) 10 2 1 9 187
      masks024 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[187]!.signs[3]! = (-1)
    rw [holo_signs_code187]
    decide
  · exact Or.inr rfl

theorem holo_row_code187_index004 :
    HoloNaturalRow directData (187 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 187 4 1439 (sortPair 26 48) (-1)
  · change directData.holoMaps[187]!.pairNumbers[4]! = 1439
    rw [holo_numbers_code187]
    decide
  · exact row_decode_of_list_query directData 1439 (sortPair 26 48) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 26 48) 2 10 9 1 187
      masks026 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[187]!.signs[4]! = (-1)
    rw [holo_signs_code187]
    decide
  · exact Or.inr rfl

theorem holo_row_code187_index005 :
    HoloNaturalRow directData (187 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 187 5 1091 (sortPair 18 56) (-1)
  · change directData.holoMaps[187]!.pairNumbers[5]! = 1091
    rw [holo_numbers_code187]
    decide
  · exact row_decode_of_list_query directData 1091 (sortPair 18 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 18 56) 10 8 1 3 187
      masks018 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[187]!.signs[5]! = (-1)
    rw [holo_signs_code187]
    decide
  · exact Or.inr rfl

theorem holo_row_code187_index006 :
    HoloNaturalRow directData (187 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 187 6 1670 (sortPair 32 54) (-1)
  · change directData.holoMaps[187]!.pairNumbers[6]! = 1670
    rw [holo_numbers_code187]
    decide
  · exact row_decode_of_list_query directData 1670 (sortPair 32 54) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 32 54) 8 10 3 1 187
      masks032 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[187]!.signs[6]! = (-1)
    rw [holo_signs_code187]
    decide
  · exact Or.inr rfl

theorem holo_row_code187_index007 :
    HoloNaturalRow directData (187 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 187 7 1898 (sortPair 39 65) (-1)
  · change directData.holoMaps[187]!.pairNumbers[7]! = 1898
    rw [holo_numbers_code187]
    decide
  · exact row_decode_of_list_query directData 1898 (sortPair 39 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 39 65) 9 8 2 3 187
      masks039 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[187]!.signs[7]! = (-1)
    rw [holo_signs_code187]
    decide
  · exact Or.inr rfl

theorem holo_row_code187_index008 :
    HoloNaturalRow directData (187 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 187 8 2039 (sortPair 45 59) (-1)
  · change directData.holoMaps[187]!.pairNumbers[8]! = 2039
    rw [holo_numbers_code187]
    decide
  · exact row_decode_of_list_query directData 2039 (sortPair 45 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 45 59) 3 2 8 9 187
      masks045 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[187]!.signs[8]! = (-1)
    rw [holo_signs_code187]
    decide
  · exact Or.inr rfl

theorem holo_rows_code187 :
    ∀ i : Fin ((holoCoordinates directData).gram 187).dimension,
      HoloRowSound directData (187 : Fin 256) i := by
  apply holo_rows_of_natural directData 187 9 holo_dimension_code187
  intro j
  fin_cases j
  · exact holo_row_code187_index000
  · exact holo_row_code187_index001
  · exact holo_row_code187_index002
  · exact holo_row_code187_index003
  · exact holo_row_code187_index004
  · exact holo_row_code187_index005
  · exact holo_row_code187_index006
  · exact holo_row_code187_index007
  · exact holo_row_code187_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data
