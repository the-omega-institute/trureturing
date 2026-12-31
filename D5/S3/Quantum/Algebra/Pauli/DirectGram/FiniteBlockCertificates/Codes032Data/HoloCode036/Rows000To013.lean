/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/HoloCode036/Rows000To013
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code036 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/HoloCode036/Rows000To013.holo_rows_code036
   digest: Exact holo_rows_code036 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes032Data.Code036Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code036_index000 :
    HoloNaturalRow directData (36 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 36 0 34 (sortPair 0 34) 1
  · change directData.holoMaps[36]!.pairNumbers[0]! = 34
    rw [holo_numbers_code036]
    decide
  · exact row_decode_of_list_query directData 34 (sortPair 0 34) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 34) 0 0 4 2 36
      masks000 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[36]!.signs[0]! = 1
    rw [holo_signs_code036]
    decide
  · exact Or.inl rfl

theorem holo_row_code036_index001 :
    HoloNaturalRow directData (36 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 36 1 288 (sortPair 4 30) 1
  · change directData.holoMaps[36]!.pairNumbers[1]! = 288
    rw [holo_numbers_code036]
    decide
  · exact row_decode_of_list_query directData 288 (sortPair 4 30) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 30) 4 0 0 2 36
      masks004 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[36]!.signs[1]! = 1
    rw [holo_signs_code036]
    decide
  · exact Or.inl rfl

theorem holo_row_code036_index002 :
    HoloNaturalRow directData (36 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 36 2 351 (sortPair 5 31) 1
  · change directData.holoMaps[36]!.pairNumbers[2]! = 351
    rw [holo_numbers_code036]
    decide
  · exact row_decode_of_list_query directData 351 (sortPair 5 31) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 31) 12 0 8 2 36
      masks005 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[36]!.signs[2]! = 1
    rw [holo_signs_code036]
    decide
  · exact Or.inl rfl

theorem holo_row_code036_index003 :
    HoloNaturalRow directData (36 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 36 3 413 (sortPair 6 32) 1
  · change directData.holoMaps[36]!.pairNumbers[3]! = 413
    rw [holo_numbers_code036]
    decide
  · exact row_decode_of_list_query directData 413 (sortPair 6 32) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 32) 12 8 8 10 36
      masks006 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[36]!.signs[3]! = 1
    rw [holo_signs_code036]
    decide
  · exact Or.inl rfl

theorem holo_row_code036_index004 :
    HoloNaturalRow directData (36 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 36 4 474 (sortPair 7 33) 1
  · change directData.holoMaps[36]!.pairNumbers[4]! = 474
    rw [holo_numbers_code036]
    decide
  · exact row_decode_of_list_query directData 474 (sortPair 7 33) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 33) 4 8 0 10 36
      masks007 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[36]!.signs[4]! = 1
    rw [holo_signs_code036]
    decide
  · exact Or.inl rfl

theorem holo_row_code036_index005 :
    HoloNaturalRow directData (36 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 36 5 1932 (sortPair 41 46) 1
  · change directData.holoMaps[36]!.pairNumbers[5]! = 1932
    rw [holo_numbers_code036]
    decide
  · exact row_decode_of_list_query directData 1932 (sortPair 41 46) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 41 46) 5 0 1 2 36
      masks041 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[36]!.signs[5]! = 1
    rw [holo_signs_code036]
    decide
  · exact Or.inl rfl

theorem holo_row_code036_index006 :
    HoloNaturalRow directData (36 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 36 6 2147 (sortPair 51 56) 1
  · change directData.holoMaps[36]!.pairNumbers[6]! = 2147
    rw [holo_numbers_code036]
    decide
  · exact row_decode_of_list_query directData 2147 (sortPair 51 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 51 56) 5 1 1 3 36
      masks051 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[36]!.signs[6]! = 1
    rw [holo_signs_code036]
    decide
  · exact Or.inl rfl

theorem holo_row_code036_index007 :
    HoloNaturalRow directData (36 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 36 7 2262 (sortPair 61 66) 1
  · change directData.holoMaps[36]!.pairNumbers[7]! = 2262
    rw [holo_numbers_code036]
    decide
  · exact row_decode_of_list_query directData 2262 (sortPair 61 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 61 66) 4 1 0 3 36
      masks061 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[36]!.signs[7]! = 1
    rw [holo_signs_code036]
    decide
  · exact Or.inl rfl

theorem holo_row_code036_index008 :
    HoloNaturalRow directData (36 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 36 8 536 (sortPair 8 36) 1
  · change directData.holoMaps[36]!.pairNumbers[8]! = 536
    rw [holo_numbers_code036]
    decide
  · exact row_decode_of_list_query directData 536 (sortPair 8 36) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 8 36) 4 4 0 6 36
      masks008 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[36]!.signs[8]! = 1
    rw [holo_signs_code036]
    decide
  · exact Or.inl rfl

theorem holo_row_code036_index009 :
    HoloNaturalRow directData (36 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 36 9 761 (sortPair 12 35) 1
  · change directData.holoMaps[36]!.pairNumbers[9]! = 761
    rw [holo_numbers_code036]
    decide
  · exact row_decode_of_list_query directData 761 (sortPair 12 35) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 12 35) 0 4 4 6 36
      masks012 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[36]!.signs[9]! = 1
    rw [holo_signs_code036]
    decide
  · exact Or.inl rfl

theorem holo_row_code036_index010 :
    HoloNaturalRow directData (36 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 36 10 1153 (sortPair 20 23) (-1)
  · change directData.holoMaps[36]!.pairNumbers[10]! = 1153
    rw [holo_numbers_code036]
    decide
  · exact row_decode_of_list_query directData 1153 (sortPair 20 23) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 20 23) 6 0 2 2 36
      masks020 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[36]!.signs[10]! = (-1)
    rw [holo_signs_code036]
    decide
  · exact Or.inr rfl

theorem holo_row_code036_index011 :
    HoloNaturalRow directData (36 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 36 11 963 (sortPair 16 27) (-1)
  · change directData.holoMaps[36]!.pairNumbers[11]! = 963
    rw [holo_numbers_code036]
    decide
  · exact row_decode_of_list_query directData 963 (sortPair 16 27) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 16 27) 2 0 6 2 36
      masks016 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[36]!.signs[11]! = (-1)
    rw [holo_signs_code036]
    decide
  · exact Or.inr rfl

theorem holo_row_code036_index012 :
    HoloNaturalRow directData (36 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 36 12 1249 (sortPair 22 28) (-1)
  · change directData.holoMaps[36]!.pairNumbers[12]! = 1249
    rw [holo_numbers_code036]
    decide
  · exact row_decode_of_list_query directData 1249 (sortPair 22 28) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 22 28) 2 4 6 6 36
      masks022 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[36]!.signs[12]! = (-1)
    rw [holo_signs_code036]
    decide
  · exact Or.inr rfl

theorem holo_row_code036_index013 :
    HoloNaturalRow directData (36 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 36 13 1205 (sortPair 21 29) (-1)
  · change directData.holoMaps[36]!.pairNumbers[13]! = 1205
    rw [holo_numbers_code036]
    decide
  · exact row_decode_of_list_query directData 1205 (sortPair 21 29) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 21 29) 6 4 2 6 36
      masks021 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[36]!.signs[13]! = (-1)
    rw [holo_signs_code036]
    decide
  · exact Or.inr rfl

theorem holo_rows_code036 :
    ∀ i : Fin ((holoCoordinates directData).gram 36).dimension,
      HoloRowSound directData (36 : Fin 256) i := by
  apply holo_rows_of_natural directData 36 14 holo_dimension_code036
  intro j
  fin_cases j
  · exact holo_row_code036_index000
  · exact holo_row_code036_index001
  · exact holo_row_code036_index002
  · exact holo_row_code036_index003
  · exact holo_row_code036_index004
  · exact holo_row_code036_index005
  · exact holo_row_code036_index006
  · exact holo_row_code036_index007
  · exact holo_row_code036_index008
  · exact holo_row_code036_index009
  · exact holo_row_code036_index010
  · exact holo_row_code036_index011
  · exact holo_row_code036_index012
  · exact holo_row_code036_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data
