/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/HoloCode100/Rows000To013
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code100 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/HoloCode100/Rows000To013.holo_rows_code100
   digest: Exact holo_rows_code100 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes096Data.Code100Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code100_index000 :
    HoloNaturalRow directData (100 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 100 0 35 (sortPair 0 35) 1
  · change directData.holoMaps[100]!.pairNumbers[0]! = 35
    rw [holo_numbers_code100]
    decide
  · exact row_decode_of_list_query directData 35 (sortPair 0 35) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 35) 0 0 4 6 100
      masks000 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[100]!.signs[0]! = 1
    rw [holo_signs_code100]
    decide
  · exact Or.inl rfl

theorem holo_row_code100_index001 :
    HoloNaturalRow directData (100 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 100 1 530 (sortPair 8 30) 1
  · change directData.holoMaps[100]!.pairNumbers[1]! = 530
    rw [holo_numbers_code100]
    decide
  · exact row_decode_of_list_query directData 530 (sortPair 8 30) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 8 30) 4 4 0 2 100
      masks008 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[100]!.signs[1]! = 1
    rw [holo_signs_code100]
    decide
  · exact Or.inl rfl

theorem holo_row_code100_index002 :
    HoloNaturalRow directData (100 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 100 2 589 (sortPair 9 31) 1
  · change directData.holoMaps[100]!.pairNumbers[2]! = 589
    rw [holo_numbers_code100]
    decide
  · exact row_decode_of_list_query directData 589 (sortPair 9 31) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 9 31) 12 4 8 2 100
      masks009 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[100]!.signs[2]! = 1
    rw [holo_signs_code100]
    decide
  · exact Or.inl rfl

theorem holo_row_code100_index003 :
    HoloNaturalRow directData (100 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 100 3 647 (sortPair 10 32) 1
  · change directData.holoMaps[100]!.pairNumbers[3]! = 647
    rw [holo_numbers_code100]
    decide
  · exact row_decode_of_list_query directData 647 (sortPair 10 32) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 32) 12 12 8 10 100
      masks010 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[100]!.signs[3]! = 1
    rw [holo_signs_code100]
    decide
  · exact Or.inl rfl

theorem holo_row_code100_index004 :
    HoloNaturalRow directData (100 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 100 4 704 (sortPair 11 33) 1
  · change directData.holoMaps[100]!.pairNumbers[4]! = 704
    rw [holo_numbers_code100]
    decide
  · exact row_decode_of_list_query directData 704 (sortPair 11 33) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 33) 4 12 0 10 100
      masks011 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[100]!.signs[4]! = 1
    rw [holo_signs_code100]
    decide
  · exact Or.inl rfl

theorem holo_row_code100_index005 :
    HoloNaturalRow directData (100 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 100 5 1957 (sortPair 42 46) 1
  · change directData.holoMaps[100]!.pairNumbers[5]! = 1957
    rw [holo_numbers_code100]
    decide
  · exact row_decode_of_list_query directData 1957 (sortPair 42 46) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 42 46) 5 4 1 2 100
      masks042 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[100]!.signs[5]! = 1
    rw [holo_signs_code100]
    decide
  · exact Or.inl rfl

theorem holo_row_code100_index006 :
    HoloNaturalRow directData (100 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 100 6 2162 (sortPair 52 56) 1
  · change directData.holoMaps[100]!.pairNumbers[6]! = 2162
    rw [holo_numbers_code100]
    decide
  · exact row_decode_of_list_query directData 2162 (sortPair 52 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 52 56) 5 5 1 3 100
      masks052 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[100]!.signs[6]! = 1
    rw [holo_signs_code100]
    decide
  · exact Or.inl rfl

theorem holo_row_code100_index007 :
    HoloNaturalRow directData (100 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 100 7 2267 (sortPair 62 66) 1
  · change directData.holoMaps[100]!.pairNumbers[7]! = 2267
    rw [holo_numbers_code100]
    decide
  · exact row_decode_of_list_query directData 2267 (sortPair 62 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 62 66) 4 5 0 3 100
      masks062 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[100]!.signs[7]! = 1
    rw [holo_signs_code100]
    decide
  · exact Or.inl rfl

theorem holo_row_code100_index008 :
    HoloNaturalRow directData (100 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 100 8 294 (sortPair 4 36) (-1)
  · change directData.holoMaps[100]!.pairNumbers[8]! = 294
    rw [holo_numbers_code100]
    decide
  · exact row_decode_of_list_query directData 294 (sortPair 4 36) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 36) 4 0 0 6 100
      masks004 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[100]!.signs[8]! = (-1)
    rw [holo_signs_code100]
    decide
  · exact Or.inr rfl

theorem holo_row_code100_index009 :
    HoloNaturalRow directData (100 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 100 9 760 (sortPair 12 34) (-1)
  · change directData.holoMaps[100]!.pairNumbers[9]! = 760
    rw [holo_numbers_code100]
    decide
  · exact row_decode_of_list_query directData 760 (sortPair 12 34) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 12 34) 0 4 4 2 100
      masks012 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[100]!.signs[9]! = (-1)
    rw [holo_signs_code100]
    decide
  · exact Or.inr rfl

theorem holo_row_code100_index010 :
    HoloNaturalRow directData (100 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 100 10 1199 (sortPair 21 23) (-1)
  · change directData.holoMaps[100]!.pairNumbers[10]! = 1199
    rw [holo_numbers_code100]
    decide
  · exact row_decode_of_list_query directData 1199 (sortPair 21 23) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 21 23) 6 4 2 2 100
      masks021 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[100]!.signs[10]! = (-1)
    rw [holo_signs_code100]
    decide
  · exact Or.inr rfl

theorem holo_row_code100_index011 :
    HoloNaturalRow directData (100 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 100 11 964 (sortPair 16 28) (-1)
  · change directData.holoMaps[100]!.pairNumbers[11]! = 964
    rw [holo_numbers_code100]
    decide
  · exact row_decode_of_list_query directData 964 (sortPair 16 28) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 16 28) 2 0 6 6 100
      masks016 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[100]!.signs[11]! = (-1)
    rw [holo_signs_code100]
    decide
  · exact Or.inr rfl

theorem holo_row_code100_index012 :
    HoloNaturalRow directData (100 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 100 12 1248 (sortPair 22 27) 1
  · change directData.holoMaps[100]!.pairNumbers[12]! = 1248
    rw [holo_numbers_code100]
    decide
  · exact row_decode_of_list_query directData 1248 (sortPair 22 27) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 22 27) 2 4 6 2 100
      masks022 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[100]!.signs[12]! = 1
    rw [holo_signs_code100]
    decide
  · exact Or.inl rfl

theorem holo_row_code100_index013 :
    HoloNaturalRow directData (100 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 100 13 1159 (sortPair 20 29) 1
  · change directData.holoMaps[100]!.pairNumbers[13]! = 1159
    rw [holo_numbers_code100]
    decide
  · exact row_decode_of_list_query directData 1159 (sortPair 20 29) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 20 29) 6 0 2 6 100
      masks020 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[100]!.signs[13]! = 1
    rw [holo_signs_code100]
    decide
  · exact Or.inl rfl

theorem holo_rows_code100 :
    ∀ i : Fin ((holoCoordinates directData).gram 100).dimension,
      HoloRowSound directData (100 : Fin 256) i := by
  apply holo_rows_of_natural directData 100 14 holo_dimension_code100
  intro j
  fin_cases j
  · exact holo_row_code100_index000
  · exact holo_row_code100_index001
  · exact holo_row_code100_index002
  · exact holo_row_code100_index003
  · exact holo_row_code100_index004
  · exact holo_row_code100_index005
  · exact holo_row_code100_index006
  · exact holo_row_code100_index007
  · exact holo_row_code100_index008
  · exact holo_row_code100_index009
  · exact holo_row_code100_index010
  · exact holo_row_code100_index011
  · exact holo_row_code100_index012
  · exact holo_row_code100_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data
