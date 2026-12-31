/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/HoloCode051/Rows000To013
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code051 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/HoloCode051/Rows000To013.holo_rows_code051
   digest: Exact holo_rows_code051 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes048Data.Code051Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code051_index000 :
    HoloNaturalRow directData (51 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 51 0 55 (sortPair 0 55) 1
  · change directData.holoMaps[51]!.pairNumbers[0]! = 55
    rw [holo_numbers_code051]
    decide
  · exact row_decode_of_list_query directData 55 (sortPair 0 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 55) 0 0 3 3 51
      masks000 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[51]!.signs[0]! = 1
    rw [holo_signs_code051]
    decide
  · exact Or.inl rfl

theorem holo_row_code051_index001 :
    HoloNaturalRow directData (51 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 51 1 1312 (sortPair 23 47) 1
  · change directData.holoMaps[51]!.pairNumbers[1]! = 1312
    rw [holo_numbers_code051]
    decide
  · exact row_decode_of_list_query directData 1312 (sortPair 23 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 23 47) 2 2 1 1 51
      masks023 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[51]!.signs[1]! = 1
    rw [holo_signs_code051]
    decide
  · exact Or.inl rfl

theorem holo_row_code051_index002 :
    HoloNaturalRow directData (51 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 51 2 1356 (sortPair 24 48) 1
  · change directData.holoMaps[51]!.pairNumbers[2]! = 1356
    rw [holo_numbers_code051]
    decide
  · exact row_decode_of_list_query directData 1356 (sortPair 24 48) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 24 48) 10 2 9 1 51
      masks024 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[51]!.signs[2]! = 1
    rw [holo_signs_code051]
    decide
  · exact Or.inl rfl

theorem holo_row_code051_index003 :
    HoloNaturalRow directData (51 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 51 3 1399 (sortPair 25 49) 1
  · change directData.holoMaps[51]!.pairNumbers[3]! = 1399
    rw [holo_numbers_code051]
    decide
  · exact row_decode_of_list_query directData 1399 (sortPair 25 49) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 25 49) 10 10 9 9 51
      masks025 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[51]!.signs[3]! = 1
    rw [holo_signs_code051]
    decide
  · exact Or.inl rfl

theorem holo_row_code051_index004 :
    HoloNaturalRow directData (51 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 51 4 1441 (sortPair 26 50) 1
  · change directData.holoMaps[51]!.pairNumbers[4]! = 1441
    rw [holo_numbers_code051]
    decide
  · exact row_decode_of_list_query directData 1441 (sortPair 26 50) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 26 50) 2 10 1 9 51
      masks026 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[51]!.signs[4]! = 1
    rw [holo_signs_code051]
    decide
  · exact Or.inl rfl

theorem holo_row_code051_index005 :
    HoloNaturalRow directData (51 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 51 5 1482 (sortPair 27 51) 1
  · change directData.holoMaps[51]!.pairNumbers[5]! = 1482
    rw [holo_numbers_code051]
    decide
  · exact row_decode_of_list_query directData 1482 (sortPair 27 51) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 27 51) 6 2 5 1 51
      masks027 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[51]!.signs[5]! = 1
    rw [holo_signs_code051]
    decide
  · exact Or.inl rfl

theorem holo_row_code051_index006 :
    HoloNaturalRow directData (51 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 51 6 1522 (sortPair 28 52) 1
  · change directData.holoMaps[51]!.pairNumbers[6]! = 1522
    rw [holo_numbers_code051]
    decide
  · exact row_decode_of_list_query directData 1522 (sortPair 28 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 28 52) 6 6 5 5 51
      masks028 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[51]!.signs[6]! = 1
    rw [holo_signs_code051]
    decide
  · exact Or.inl rfl

theorem holo_row_code051_index007 :
    HoloNaturalRow directData (51 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 51 7 1561 (sortPair 29 53) 1
  · change directData.holoMaps[51]!.pairNumbers[7]! = 1561
    rw [holo_numbers_code051]
    decide
  · exact row_decode_of_list_query directData 1561 (sortPair 29 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 29 53) 2 6 1 5 51
      masks029 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[51]!.signs[7]! = 1
    rw [holo_signs_code051]
    decide
  · exact Or.inl rfl

theorem holo_row_code051_index008 :
    HoloNaturalRow directData (51 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 51 8 992 (sortPair 16 56) (-1)
  · change directData.holoMaps[51]!.pairNumbers[8]! = 992
    rw [holo_numbers_code051]
    decide
  · exact row_decode_of_list_query directData 992 (sortPair 16 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 16 56) 2 0 1 3 51
      masks016 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[51]!.signs[8]! = (-1)
    rw [holo_signs_code051]
    decide
  · exact Or.inr rfl

theorem holo_row_code051_index009 :
    HoloNaturalRow directData (51 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 51 9 1599 (sortPair 30 54) (-1)
  · change directData.holoMaps[51]!.pairNumbers[9]! = 1599
    rw [holo_numbers_code051]
    decide
  · exact row_decode_of_list_query directData 1599 (sortPair 30 54) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 30 54) 0 2 3 1 51
      masks030 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[51]!.signs[9]! = (-1)
    rw [holo_signs_code051]
    decide
  · exact Or.inr rfl

theorem holo_row_code051_index010 :
    HoloNaturalRow directData (51 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 51 10 1841 (sortPair 37 65) (-1)
  · change directData.holoMaps[51]!.pairNumbers[10]! = 1841
    rw [holo_numbers_code051]
    decide
  · exact row_decode_of_list_query directData 1841 (sortPair 37 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 37 65) 1 0 2 3 51
      masks037 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[51]!.signs[10]! = (-1)
    rw [holo_signs_code051]
    decide
  · exact Or.inr rfl

theorem holo_row_code051_index011 :
    HoloNaturalRow directData (51 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 51 11 2037 (sortPair 45 57) (-1)
  · change directData.holoMaps[51]!.pairNumbers[11]! = 2037
    rw [holo_numbers_code051]
    decide
  · exact row_decode_of_list_query directData 2037 (sortPair 45 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 45 57) 3 2 0 1 51
      masks045 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[51]!.signs[11]! = (-1)
    rw [holo_signs_code051]
    decide
  · exact Or.inr rfl

theorem holo_row_code051_index012 :
    HoloNaturalRow directData (51 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 51 12 2024 (sortPair 44 66) 1
  · change directData.holoMaps[51]!.pairNumbers[12]! = 2024
    rw [holo_numbers_code051]
    decide
  · exact row_decode_of_list_query directData 2024 (sortPair 44 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 44 66) 3 0 0 3 51
      masks044 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[51]!.signs[12]! = 1
    rw [holo_signs_code051]
    decide
  · exact Or.inl rfl

theorem holo_row_code051_index013 :
    HoloNaturalRow directData (51 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 51 13 2065 (sortPair 46 64) 1
  · change directData.holoMaps[51]!.pairNumbers[13]! = 2065
    rw [holo_numbers_code051]
    decide
  · exact row_decode_of_list_query directData 2065 (sortPair 46 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 46 64) 1 2 2 1 51
      masks046 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[51]!.signs[13]! = 1
    rw [holo_signs_code051]
    decide
  · exact Or.inl rfl

theorem holo_rows_code051 :
    ∀ i : Fin ((holoCoordinates directData).gram 51).dimension,
      HoloRowSound directData (51 : Fin 256) i := by
  apply holo_rows_of_natural directData 51 14 holo_dimension_code051
  intro j
  fin_cases j
  · exact holo_row_code051_index000
  · exact holo_row_code051_index001
  · exact holo_row_code051_index002
  · exact holo_row_code051_index003
  · exact holo_row_code051_index004
  · exact holo_row_code051_index005
  · exact holo_row_code051_index006
  · exact holo_row_code051_index007
  · exact holo_row_code051_index008
  · exact holo_row_code051_index009
  · exact holo_row_code051_index010
  · exact holo_row_code051_index011
  · exact holo_row_code051_index012
  · exact holo_row_code051_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data
