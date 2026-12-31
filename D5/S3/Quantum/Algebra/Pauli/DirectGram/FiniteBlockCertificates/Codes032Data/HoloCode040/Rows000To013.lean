/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/HoloCode040/Rows000To013
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code040 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/HoloCode040/Rows000To013.holo_rows_code040
   digest: Exact holo_rows_code040 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes032Data.Code040Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code040_index000 :
    HoloNaturalRow directData (40 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 40 0 31 (sortPair 0 31) 1
  · change directData.holoMaps[40]!.pairNumbers[0]! = 31
    rw [holo_numbers_code040]
    decide
  · exact row_decode_of_list_query directData 31 (sortPair 0 31) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 31) 0 0 8 2 40
      masks000 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[40]!.signs[0]! = 1
    rw [holo_signs_code040]
    decide
  · exact Or.inl rfl

theorem holo_row_code040_index001 :
    HoloNaturalRow directData (40 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 40 1 96 (sortPair 1 30) 1
  · change directData.holoMaps[40]!.pairNumbers[1]! = 96
    rw [holo_numbers_code040]
    decide
  · exact row_decode_of_list_query directData 96 (sortPair 1 30) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 30) 8 0 0 2 40
      masks001 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[40]!.signs[1]! = 1
    rw [holo_signs_code040]
    decide
  · exact Or.inl rfl

theorem holo_row_code040_index002 :
    HoloNaturalRow directData (40 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 40 2 354 (sortPair 5 34) 1
  · change directData.holoMaps[40]!.pairNumbers[2]! = 354
    rw [holo_numbers_code040]
    decide
  · exact row_decode_of_list_query directData 354 (sortPair 5 34) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 34) 12 0 4 2 40
      masks005 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[40]!.signs[2]! = 1
    rw [holo_signs_code040]
    decide
  · exact Or.inl rfl

theorem holo_row_code040_index003 :
    HoloNaturalRow directData (40 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 40 3 593 (sortPair 9 35) 1
  · change directData.holoMaps[40]!.pairNumbers[3]! = 593
    rw [holo_numbers_code040]
    decide
  · exact row_decode_of_list_query directData 593 (sortPair 9 35) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 9 35) 12 4 4 6 40
      masks009 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[40]!.signs[3]! = 1
    rw [holo_signs_code040]
    decide
  · exact Or.inl rfl

theorem holo_row_code040_index004 :
    HoloNaturalRow directData (40 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 40 4 816 (sortPair 13 36) 1
  · change directData.holoMaps[40]!.pairNumbers[4]! = 816
    rw [holo_numbers_code040]
    decide
  · exact row_decode_of_list_query directData 816 (sortPair 13 36) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 13 36) 8 4 0 6 40
      masks013 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[40]!.signs[4]! = 1
    rw [holo_signs_code040]
    decide
  · exact Or.inl rfl

theorem holo_row_code040_index005 :
    HoloNaturalRow directData (40 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 40 5 1851 (sortPair 38 46) 1
  · change directData.holoMaps[40]!.pairNumbers[5]! = 1851
    rw [holo_numbers_code040]
    decide
  · exact row_decode_of_list_query directData 1851 (sortPair 38 46) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 38 46) 9 0 1 2 40
      masks038 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[40]!.signs[5]! = 1
    rw [holo_signs_code040]
    decide
  · exact Or.inl rfl

theorem holo_row_code040_index006 :
    HoloNaturalRow directData (40 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 40 6 2096 (sortPair 48 56) 1
  · change directData.holoMaps[40]!.pairNumbers[6]! = 2096
    rw [holo_numbers_code040]
    decide
  · exact row_decode_of_list_query directData 2096 (sortPair 48 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 48 56) 9 1 1 3 40
      masks048 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[40]!.signs[6]! = 1
    rw [holo_signs_code040]
    decide
  · exact Or.inl rfl

theorem holo_row_code040_index007 :
    HoloNaturalRow directData (40 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 40 7 2241 (sortPair 58 66) 1
  · change directData.holoMaps[40]!.pairNumbers[7]! = 2241
    rw [holo_numbers_code040]
    decide
  · exact row_decode_of_list_query directData 2241 (sortPair 58 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 58 66) 8 1 0 3 40
      masks058 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[40]!.signs[7]! = 1
    rw [holo_signs_code040]
    decide
  · exact Or.inl rfl

theorem holo_row_code040_index008 :
    HoloNaturalRow directData (40 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 40 8 164 (sortPair 2 33) 1
  · change directData.holoMaps[40]!.pairNumbers[8]! = 164
    rw [holo_numbers_code040]
    decide
  · exact row_decode_of_list_query directData 164 (sortPair 2 33) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 33) 8 8 0 10 40
      masks002 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[40]!.signs[8]! = 1
    rw [holo_signs_code040]
    decide
  · exact Or.inl rfl

theorem holo_row_code040_index009 :
    HoloNaturalRow directData (40 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 40 9 227 (sortPair 3 32) 1
  · change directData.holoMaps[40]!.pairNumbers[9]! = 227
    rw [holo_numbers_code040]
    decide
  · exact row_decode_of_list_query directData 227 (sortPair 3 32) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 32) 0 8 8 10 40
      masks003 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[40]!.signs[9]! = 1
    rw [holo_signs_code040]
    decide
  · exact Or.inl rfl

theorem holo_row_code040_index010 :
    HoloNaturalRow directData (40 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 40 10 1009 (sortPair 17 23) (-1)
  · change directData.holoMaps[40]!.pairNumbers[10]! = 1009
    rw [holo_numbers_code040]
    decide
  · exact row_decode_of_list_query directData 1009 (sortPair 17 23) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 17 23) 10 0 2 2 40
      masks017 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[40]!.signs[10]! = (-1)
    rw [holo_signs_code040]
    decide
  · exact Or.inr rfl

theorem holo_row_code040_index011 :
    HoloNaturalRow directData (40 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 40 11 960 (sortPair 16 24) (-1)
  · change directData.holoMaps[40]!.pairNumbers[11]! = 960
    rw [holo_numbers_code040]
    decide
  · exact row_decode_of_list_query directData 960 (sortPair 16 24) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 16 24) 2 0 10 2 40
      masks016 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[40]!.signs[11]! = (-1)
    rw [holo_signs_code040]
    decide
  · exact Or.inr rfl

theorem holo_row_code040_index012 :
    HoloNaturalRow directData (40 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 40 12 1108 (sortPair 19 25) (-1)
  · change directData.holoMaps[40]!.pairNumbers[12]! = 1108
    rw [holo_numbers_code040]
    decide
  · exact row_decode_of_list_query directData 1108 (sortPair 19 25) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 19 25) 2 8 10 10 40
      masks019 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[40]!.signs[12]! = (-1)
    rw [holo_signs_code040]
    decide
  · exact Or.inr rfl

theorem holo_row_code040_index013 :
    HoloNaturalRow directData (40 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 40 13 1061 (sortPair 18 26) (-1)
  · change directData.holoMaps[40]!.pairNumbers[13]! = 1061
    rw [holo_numbers_code040]
    decide
  · exact row_decode_of_list_query directData 1061 (sortPair 18 26) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 18 26) 10 8 2 10 40
      masks018 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[40]!.signs[13]! = (-1)
    rw [holo_signs_code040]
    decide
  · exact Or.inr rfl

theorem holo_rows_code040 :
    ∀ i : Fin ((holoCoordinates directData).gram 40).dimension,
      HoloRowSound directData (40 : Fin 256) i := by
  apply holo_rows_of_natural directData 40 14 holo_dimension_code040
  intro j
  fin_cases j
  · exact holo_row_code040_index000
  · exact holo_row_code040_index001
  · exact holo_row_code040_index002
  · exact holo_row_code040_index003
  · exact holo_row_code040_index004
  · exact holo_row_code040_index005
  · exact holo_row_code040_index006
  · exact holo_row_code040_index007
  · exact holo_row_code040_index008
  · exact holo_row_code040_index009
  · exact holo_row_code040_index010
  · exact holo_row_code040_index011
  · exact holo_row_code040_index012
  · exact holo_row_code040_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data
