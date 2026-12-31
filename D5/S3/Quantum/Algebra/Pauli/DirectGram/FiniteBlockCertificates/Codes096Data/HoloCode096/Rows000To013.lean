/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/HoloCode096/Rows000To013
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code096 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/HoloCode096/Rows000To013.holo_rows_code096
   digest: Exact holo_rows_code096 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes096Data.Code096Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code096_index000 :
    HoloNaturalRow directData (96 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 96 0 36 (sortPair 0 36) 1
  · change directData.holoMaps[96]!.pairNumbers[0]! = 36
    rw [holo_numbers_code096]
    decide
  · exact row_decode_of_list_query directData 36 (sortPair 0 36) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 36) 0 0 0 6 96
      masks000 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[96]!.signs[0]! = 1
    rw [holo_signs_code096]
    decide
  · exact Or.inl rfl

theorem holo_row_code096_index001 :
    HoloNaturalRow directData (96 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 96 1 756 (sortPair 12 30) 1
  · change directData.holoMaps[96]!.pairNumbers[1]! = 756
    rw [holo_numbers_code096]
    decide
  · exact row_decode_of_list_query directData 756 (sortPair 12 30) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 12 30) 0 4 0 2 96
      masks012 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[96]!.signs[1]! = 1
    rw [holo_signs_code096]
    decide
  · exact Or.inl rfl

theorem holo_row_code096_index002 :
    HoloNaturalRow directData (96 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 96 2 811 (sortPair 13 31) 1
  · change directData.holoMaps[96]!.pairNumbers[2]! = 811
    rw [holo_numbers_code096]
    decide
  · exact row_decode_of_list_query directData 811 (sortPair 13 31) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 13 31) 8 4 8 2 96
      masks013 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[96]!.signs[2]! = 1
    rw [holo_signs_code096]
    decide
  · exact Or.inl rfl

theorem holo_row_code096_index003 :
    HoloNaturalRow directData (96 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 96 3 865 (sortPair 14 32) 1
  · change directData.holoMaps[96]!.pairNumbers[3]! = 865
    rw [holo_numbers_code096]
    decide
  · exact row_decode_of_list_query directData 865 (sortPair 14 32) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 32) 8 12 8 10 96
      masks014 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[96]!.signs[3]! = 1
    rw [holo_signs_code096]
    decide
  · exact Or.inl rfl

theorem holo_row_code096_index004 :
    HoloNaturalRow directData (96 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 96 4 918 (sortPair 15 33) 1
  · change directData.holoMaps[96]!.pairNumbers[4]! = 918
    rw [holo_numbers_code096]
    decide
  · exact row_decode_of_list_query directData 918 (sortPair 15 33) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 33) 0 12 0 10 96
      masks015 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[96]!.signs[4]! = 1
    rw [holo_signs_code096]
    decide
  · exact Or.inl rfl

theorem holo_row_code096_index005 :
    HoloNaturalRow directData (96 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 96 5 1981 (sortPair 43 46) 1
  · change directData.holoMaps[96]!.pairNumbers[5]! = 1981
    rw [holo_numbers_code096]
    decide
  · exact row_decode_of_list_query directData 1981 (sortPair 43 46) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 43 46) 1 4 1 2 96
      masks043 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[96]!.signs[5]! = 1
    rw [holo_signs_code096]
    decide
  · exact Or.inl rfl

theorem holo_row_code096_index006 :
    HoloNaturalRow directData (96 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 96 6 2176 (sortPair 53 56) 1
  · change directData.holoMaps[96]!.pairNumbers[6]! = 2176
    rw [holo_numbers_code096]
    decide
  · exact row_decode_of_list_query directData 2176 (sortPair 53 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 53 56) 1 5 1 3 96
      masks053 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[96]!.signs[6]! = 1
    rw [holo_signs_code096]
    decide
  · exact Or.inl rfl

theorem holo_row_code096_index007 :
    HoloNaturalRow directData (96 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 96 7 2271 (sortPair 63 66) 1
  · change directData.holoMaps[96]!.pairNumbers[7]! = 2271
    rw [holo_numbers_code096]
    decide
  · exact row_decode_of_list_query directData 2271 (sortPair 63 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 63 66) 0 5 0 3 96
      masks063 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[96]!.signs[7]! = 1
    rw [holo_signs_code096]
    decide
  · exact Or.inl rfl

theorem holo_row_code096_index008 :
    HoloNaturalRow directData (96 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 96 8 534 (sortPair 8 34) (-1)
  · change directData.holoMaps[96]!.pairNumbers[8]! = 534
    rw [holo_numbers_code096]
    decide
  · exact row_decode_of_list_query directData 534 (sortPair 8 34) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 8 34) 4 4 4 2 96
      masks008 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[96]!.signs[8]! = (-1)
    rw [holo_signs_code096]
    decide
  · exact Or.inr rfl

theorem holo_row_code096_index009 :
    HoloNaturalRow directData (96 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 96 9 293 (sortPair 4 35) (-1)
  · change directData.holoMaps[96]!.pairNumbers[9]! = 293
    rw [holo_numbers_code096]
    decide
  · exact row_decode_of_list_query directData 293 (sortPair 4 35) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 35) 4 0 4 6 96
      masks004 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[96]!.signs[9]! = (-1)
    rw [holo_signs_code096]
    decide
  · exact Or.inr rfl

theorem holo_row_code096_index010 :
    HoloNaturalRow directData (96 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 96 10 1244 (sortPair 22 23) (-1)
  · change directData.holoMaps[96]!.pairNumbers[10]! = 1244
    rw [holo_numbers_code096]
    decide
  · exact row_decode_of_list_query directData 1244 (sortPair 22 23) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 22 23) 2 4 2 2 96
      masks022 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[96]!.signs[10]! = (-1)
    rw [holo_signs_code096]
    decide
  · exact Or.inr rfl

theorem holo_row_code096_index011 :
    HoloNaturalRow directData (96 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 96 11 965 (sortPair 16 29) (-1)
  · change directData.holoMaps[96]!.pairNumbers[11]! = 965
    rw [holo_numbers_code096]
    decide
  · exact row_decode_of_list_query directData 965 (sortPair 16 29) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 16 29) 2 0 2 6 96
      masks016 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[96]!.signs[11]! = (-1)
    rw [holo_signs_code096]
    decide
  · exact Or.inr rfl

theorem holo_row_code096_index012 :
    HoloNaturalRow directData (96 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 96 12 1158 (sortPair 20 28) 1
  · change directData.holoMaps[96]!.pairNumbers[12]! = 1158
    rw [holo_numbers_code096]
    decide
  · exact row_decode_of_list_query directData 1158 (sortPair 20 28) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 20 28) 6 0 6 6 96
      masks020 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[96]!.signs[12]! = 1
    rw [holo_signs_code096]
    decide
  · exact Or.inl rfl

theorem holo_row_code096_index013 :
    HoloNaturalRow directData (96 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 96 13 1203 (sortPair 21 27) 1
  · change directData.holoMaps[96]!.pairNumbers[13]! = 1203
    rw [holo_numbers_code096]
    decide
  · exact row_decode_of_list_query directData 1203 (sortPair 21 27) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 21 27) 6 4 6 2 96
      masks021 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[96]!.signs[13]! = 1
    rw [holo_signs_code096]
    decide
  · exact Or.inl rfl

theorem holo_rows_code096 :
    ∀ i : Fin ((holoCoordinates directData).gram 96).dimension,
      HoloRowSound directData (96 : Fin 256) i := by
  apply holo_rows_of_natural directData 96 14 holo_dimension_code096
  intro j
  fin_cases j
  · exact holo_row_code096_index000
  · exact holo_row_code096_index001
  · exact holo_row_code096_index002
  · exact holo_row_code096_index003
  · exact holo_row_code096_index004
  · exact holo_row_code096_index005
  · exact holo_row_code096_index006
  · exact holo_row_code096_index007
  · exact holo_row_code096_index008
  · exact holo_row_code096_index009
  · exact holo_row_code096_index010
  · exact holo_row_code096_index011
  · exact holo_row_code096_index012
  · exact holo_row_code096_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data
