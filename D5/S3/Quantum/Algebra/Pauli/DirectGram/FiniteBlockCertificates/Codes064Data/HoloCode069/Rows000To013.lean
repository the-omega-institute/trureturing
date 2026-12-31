/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/HoloCode069/Rows000To013
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code069 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/HoloCode069/Rows000To013.holo_rows_code069
   digest: Exact holo_rows_code069 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes064Data.Code069Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code069_index000 :
    HoloNaturalRow directData (69 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 69 0 42 (sortPair 0 42) 1
  · change directData.holoMaps[69]!.pairNumbers[0]! = 42
    rw [holo_numbers_code069]
    decide
  · exact row_decode_of_list_query directData 42 (sortPair 0 42) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 42) 0 0 5 4 69
      masks000 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[69]!.signs[0]! = 1
    rw [holo_signs_code069]
    decide
  · exact Or.inl rfl

theorem holo_row_code069_index001 :
    HoloNaturalRow directData (69 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 69 1 537 (sortPair 8 37) 1
  · change directData.holoMaps[69]!.pairNumbers[1]! = 537
    rw [holo_numbers_code069]
    decide
  · exact row_decode_of_list_query directData 537 (sortPair 8 37) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 8 37) 4 4 1 0 69
      masks008 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[69]!.signs[1]! = 1
    rw [holo_signs_code069]
    decide
  · exact Or.inl rfl

theorem holo_row_code069_index002 :
    HoloNaturalRow directData (69 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 69 2 596 (sortPair 9 38) 1
  · change directData.holoMaps[69]!.pairNumbers[2]! = 596
    rw [holo_numbers_code069]
    decide
  · exact row_decode_of_list_query directData 596 (sortPair 9 38) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 9 38) 12 4 9 0 69
      masks009 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[69]!.signs[2]! = 1
    rw [holo_signs_code069]
    decide
  · exact Or.inl rfl

theorem holo_row_code069_index003 :
    HoloNaturalRow directData (69 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 69 3 654 (sortPair 10 39) 1
  · change directData.holoMaps[69]!.pairNumbers[3]! = 654
    rw [holo_numbers_code069]
    decide
  · exact row_decode_of_list_query directData 654 (sortPair 10 39) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 39) 12 12 9 8 69
      masks010 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[69]!.signs[3]! = 1
    rw [holo_signs_code069]
    decide
  · exact Or.inl rfl

theorem holo_row_code069_index004 :
    HoloNaturalRow directData (69 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 69 4 711 (sortPair 11 40) 1
  · change directData.holoMaps[69]!.pairNumbers[4]! = 711
    rw [holo_numbers_code069]
    decide
  · exact row_decode_of_list_query directData 711 (sortPair 11 40) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 40) 4 12 1 8 69
      masks011 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[69]!.signs[4]! = 1
    rw [holo_signs_code069]
    decide
  · exact Or.inl rfl

theorem holo_row_code069_index005 :
    HoloNaturalRow directData (69 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 69 5 1220 (sortPair 21 44) 1
  · change directData.holoMaps[69]!.pairNumbers[5]! = 1220
    rw [holo_numbers_code069]
    decide
  · exact row_decode_of_list_query directData 1220 (sortPair 21 44) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 21 44) 6 4 3 0 69
      masks021 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[69]!.signs[5]! = 1
    rw [holo_signs_code069]
    decide
  · exact Or.inl rfl

theorem holo_row_code069_index006 :
    HoloNaturalRow directData (69 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 69 6 1515 (sortPair 28 45) 1
  · change directData.holoMaps[69]!.pairNumbers[6]! = 1515
    rw [holo_numbers_code069]
    decide
  · exact row_decode_of_list_query directData 1515 (sortPair 28 45) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 28 45) 6 6 3 2 69
      masks028 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[69]!.signs[6]! = 1
    rw [holo_signs_code069]
    decide
  · exact Or.inl rfl

theorem holo_row_code069_index007 :
    HoloNaturalRow directData (69 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 69 7 1761 (sortPair 35 46) 1
  · change directData.holoMaps[69]!.pairNumbers[7]! = 1761
    rw [holo_numbers_code069]
    decide
  · exact row_decode_of_list_query directData 1761 (sortPair 35 46) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 35 46) 4 6 1 2 69
      masks035 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[69]!.signs[7]! = 1
    rw [holo_signs_code069]
    decide
  · exact Or.inl rfl

theorem holo_row_code069_index008 :
    HoloNaturalRow directData (69 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 69 8 301 (sortPair 4 43) (-1)
  · change directData.holoMaps[69]!.pairNumbers[8]! = 301
    rw [holo_numbers_code069]
    decide
  · exact row_decode_of_list_query directData 301 (sortPair 4 43) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 43) 4 0 1 4 69
      masks004 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[69]!.signs[8]! = (-1)
    rw [holo_signs_code069]
    decide
  · exact Or.inr rfl

theorem holo_row_code069_index009 :
    HoloNaturalRow directData (69 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 69 9 767 (sortPair 12 41) (-1)
  · change directData.holoMaps[69]!.pairNumbers[9]! = 767
    rw [holo_numbers_code069]
    decide
  · exact row_decode_of_list_query directData 767 (sortPair 12 41) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 12 41) 0 4 5 0 69
      masks012 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[69]!.signs[9]! = (-1)
    rw [holo_signs_code069]
    decide
  · exact Or.inr rfl

theorem holo_row_code069_index010 :
    HoloNaturalRow directData (69 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 69 10 2083 (sortPair 47 62) 1
  · change directData.holoMaps[69]!.pairNumbers[10]! = 2083
    rw [holo_numbers_code069]
    decide
  · exact row_decode_of_list_query directData 2083 (sortPair 47 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 47 62) 1 1 4 5 69
      masks047 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[69]!.signs[10]! = 1
    rw [holo_signs_code069]
    decide
  · exact Or.inl rfl

theorem holo_row_code069_index011 :
    HoloNaturalRow directData (69 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 69 11 2163 (sortPair 52 57) 1
  · change directData.holoMaps[69]!.pairNumbers[11]! = 2163
    rw [holo_numbers_code069]
    decide
  · exact row_decode_of_list_query directData 2163 (sortPair 52 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 52 57) 5 5 0 1 69
      masks052 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[69]!.signs[11]! = 1
    rw [holo_signs_code069]
    decide
  · exact Or.inl rfl

theorem holo_row_code069_index012 :
    HoloNaturalRow directData (69 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 69 12 2154 (sortPair 51 63) (-1)
  · change directData.holoMaps[69]!.pairNumbers[12]! = 2154
    rw [holo_numbers_code069]
    decide
  · exact row_decode_of_list_query directData 2154 (sortPair 51 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 51 63) 5 1 0 5 69
      masks051 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[69]!.signs[12]! = (-1)
    rw [holo_signs_code069]
    decide
  · exact Or.inr rfl

theorem holo_row_code069_index013 :
    HoloNaturalRow directData (69 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 69 13 2181 (sortPair 53 61) (-1)
  · change directData.holoMaps[69]!.pairNumbers[13]! = 2181
    rw [holo_numbers_code069]
    decide
  · exact row_decode_of_list_query directData 2181 (sortPair 53 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 53 61) 1 5 4 1 69
      masks053 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[69]!.signs[13]! = (-1)
    rw [holo_signs_code069]
    decide
  · exact Or.inr rfl

theorem holo_rows_code069 :
    ∀ i : Fin ((holoCoordinates directData).gram 69).dimension,
      HoloRowSound directData (69 : Fin 256) i := by
  apply holo_rows_of_natural directData 69 14 holo_dimension_code069
  intro j
  fin_cases j
  · exact holo_row_code069_index000
  · exact holo_row_code069_index001
  · exact holo_row_code069_index002
  · exact holo_row_code069_index003
  · exact holo_row_code069_index004
  · exact holo_row_code069_index005
  · exact holo_row_code069_index006
  · exact holo_row_code069_index007
  · exact holo_row_code069_index008
  · exact holo_row_code069_index009
  · exact holo_row_code069_index010
  · exact holo_row_code069_index011
  · exact holo_row_code069_index012
  · exact holo_row_code069_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data
