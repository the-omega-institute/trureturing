/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/HoloCode200/Rows000To013
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code200 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/HoloCode200/Rows000To013.holo_rows_code200
   digest: Exact holo_rows_code200 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes192Data.Code200Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code200_index000 :
    HoloNaturalRow directData (200 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 200 0 14 (sortPair 0 14) 1
  · change directData.holoMaps[200]!.pairNumbers[0]! = 14
    rw [holo_numbers_code200]
    decide
  · exact row_decode_of_list_query directData 14 (sortPair 0 14) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 14) 0 0 8 12 200
      masks000 masks014 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[200]!.signs[0]! = 1
    rw [holo_signs_code200]
    decide
  · exact Or.inl rfl

theorem holo_row_code200_index001 :
    HoloNaturalRow directData (200 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 200 1 143 (sortPair 2 12) 1
  · change directData.holoMaps[200]!.pairNumbers[1]! = 143
    rw [holo_numbers_code200]
    decide
  · exact row_decode_of_list_query directData 143 (sortPair 2 12) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 12) 8 8 0 4 200
      masks002 masks012 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[200]!.signs[1]! = 1
    rw [holo_signs_code200]
    decide
  · exact Or.inl rfl

theorem holo_row_code200_index002 :
    HoloNaturalRow directData (200 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 200 2 1057 (sortPair 18 22) 1
  · change directData.holoMaps[200]!.pairNumbers[2]! = 1057
    rw [holo_numbers_code200]
    decide
  · exact row_decode_of_list_query directData 1057 (sortPair 18 22) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 18 22) 10 8 2 4 200
      masks018 masks022 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[200]!.signs[2]! = 1
    rw [holo_signs_code200]
    decide
  · exact Or.inl rfl

theorem holo_row_code200_index003 :
    HoloNaturalRow directData (200 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 200 3 1379 (sortPair 25 29) 1
  · change directData.holoMaps[200]!.pairNumbers[3]! = 1379
    rw [holo_numbers_code200]
    decide
  · exact row_decode_of_list_query directData 1379 (sortPair 25 29) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 25 29) 10 10 2 6 200
      masks025 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[200]!.signs[3]! = 1
    rw [holo_signs_code200]
    decide
  · exact Or.inl rfl

theorem holo_row_code200_index004 :
    HoloNaturalRow directData (200 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 200 4 1652 (sortPair 32 36) 1
  · change directData.holoMaps[200]!.pairNumbers[4]! = 1652
    rw [holo_numbers_code200]
    decide
  · exact row_decode_of_list_query directData 1652 (sortPair 32 36) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 32 36) 8 10 0 6 200
      masks032 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[200]!.signs[4]! = 1
    rw [holo_signs_code200]
    decide
  · exact Or.inl rfl

theorem holo_row_code200_index005 :
    HoloNaturalRow directData (200 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 200 5 1876 (sortPair 39 43) 1
  · change directData.holoMaps[200]!.pairNumbers[5]! = 1876
    rw [holo_numbers_code200]
    decide
  · exact row_decode_of_list_query directData 1876 (sortPair 39 43) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 39 43) 9 8 1 4 200
      masks039 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[200]!.signs[5]! = 1
    rw [holo_signs_code200]
    decide
  · exact Or.inl rfl

theorem holo_row_code200_index006 :
    HoloNaturalRow directData (200 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 200 6 2111 (sortPair 49 53) 1
  · change directData.holoMaps[200]!.pairNumbers[6]! = 2111
    rw [holo_numbers_code200]
    decide
  · exact row_decode_of_list_query directData 2111 (sortPair 49 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 49 53) 9 9 1 5 200
      masks049 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[200]!.signs[6]! = 1
    rw [holo_signs_code200]
    decide
  · exact Or.inl rfl

theorem holo_row_code200_index007 :
    HoloNaturalRow directData (200 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 200 7 2246 (sortPair 59 63) 1
  · change directData.holoMaps[200]!.pairNumbers[7]! = 2246
    rw [holo_numbers_code200]
    decide
  · exact row_decode_of_list_query directData 2246 (sortPair 59 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 59 63) 8 9 0 5 200
      masks059 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[200]!.signs[7]! = 1
    rw [holo_signs_code200]
    decide
  · exact Or.inl rfl

theorem holo_row_code200_index008 :
    HoloNaturalRow directData (200 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 200 8 81 (sortPair 1 15) (-1)
  · change directData.holoMaps[200]!.pairNumbers[8]! = 81
    rw [holo_numbers_code200]
    decide
  · exact row_decode_of_list_query directData 81 (sortPair 1 15) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 15) 8 0 0 12 200
      masks001 masks015 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[200]!.signs[8]! = (-1)
    rw [holo_signs_code200]
    decide
  · exact Or.inr rfl

theorem holo_row_code200_index009 :
    HoloNaturalRow directData (200 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 200 9 208 (sortPair 3 13) (-1)
  · change directData.holoMaps[200]!.pairNumbers[9]! = 208
    rw [holo_numbers_code200]
    decide
  · exact row_decode_of_list_query directData 208 (sortPair 3 13) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 13) 0 8 8 4 200
      masks003 masks013 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[200]!.signs[9]! = (-1)
    rw [holo_signs_code200]
    decide
  · exact Or.inr rfl

theorem holo_row_code200_index010 :
    HoloNaturalRow directData (200 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 200 10 389 (sortPair 6 8) (-1)
  · change directData.holoMaps[200]!.pairNumbers[10]! = 389
    rw [holo_numbers_code200]
    decide
  · exact row_decode_of_list_query directData 389 (sortPair 6 8) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 8) 12 8 4 4 200
      masks006 masks008 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[200]!.signs[10]! = (-1)
    rw [holo_signs_code200]
    decide
  · exact Or.inr rfl

theorem holo_row_code200_index011 :
    HoloNaturalRow directData (200 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 200 11 268 (sortPair 4 10) (-1)
  · change directData.holoMaps[200]!.pairNumbers[11]! = 268
    rw [holo_numbers_code200]
    decide
  · exact row_decode_of_list_query directData 268 (sortPair 4 10) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 10) 4 0 12 12 200
      masks004 masks010 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[200]!.signs[11]! = (-1)
    rw [holo_signs_code200]
    decide
  · exact Or.inr rfl

theorem holo_row_code200_index012 :
    HoloNaturalRow directData (200 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 200 12 450 (sortPair 7 9) 1
  · change directData.holoMaps[200]!.pairNumbers[12]! = 450
    rw [holo_numbers_code200]
    decide
  · exact row_decode_of_list_query directData 450 (sortPair 7 9) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 9) 4 8 12 4 200
      masks007 masks009 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[200]!.signs[12]! = 1
    rw [holo_signs_code200]
    decide
  · exact Or.inl rfl

theorem holo_row_code200_index013 :
    HoloNaturalRow directData (200 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 200 13 331 (sortPair 5 11) 1
  · change directData.holoMaps[200]!.pairNumbers[13]! = 331
    rw [holo_numbers_code200]
    decide
  · exact row_decode_of_list_query directData 331 (sortPair 5 11) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 11) 12 0 4 12 200
      masks005 masks011 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[200]!.signs[13]! = 1
    rw [holo_signs_code200]
    decide
  · exact Or.inl rfl

theorem holo_rows_code200 :
    ∀ i : Fin ((holoCoordinates directData).gram 200).dimension,
      HoloRowSound directData (200 : Fin 256) i := by
  apply holo_rows_of_natural directData 200 14 holo_dimension_code200
  intro j
  fin_cases j
  · exact holo_row_code200_index000
  · exact holo_row_code200_index001
  · exact holo_row_code200_index002
  · exact holo_row_code200_index003
  · exact holo_row_code200_index004
  · exact holo_row_code200_index005
  · exact holo_row_code200_index006
  · exact holo_row_code200_index007
  · exact holo_row_code200_index008
  · exact holo_row_code200_index009
  · exact holo_row_code200_index010
  · exact holo_row_code200_index011
  · exact holo_row_code200_index012
  · exact holo_row_code200_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data
