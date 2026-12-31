/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/HoloCode192/Rows000To013
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code192 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/HoloCode192/Rows000To013.holo_rows_code192
   digest: Exact holo_rows_code192 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes192Data.Code192Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code192_index000 :
    HoloNaturalRow directData (192 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 192 0 15 (sortPair 0 15) 1
  · change directData.holoMaps[192]!.pairNumbers[0]! = 15
    rw [holo_numbers_code192]
    decide
  · exact row_decode_of_list_query directData 15 (sortPair 0 15) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 15) 0 0 0 12 192
      masks000 masks015 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[192]!.signs[0]! = 1
    rw [holo_signs_code192]
    decide
  · exact Or.inl rfl

theorem holo_row_code192_index001 :
    HoloNaturalRow directData (192 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 192 1 207 (sortPair 3 12) 1
  · change directData.holoMaps[192]!.pairNumbers[1]! = 207
    rw [holo_numbers_code192]
    decide
  · exact row_decode_of_list_query directData 207 (sortPair 3 12) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 12) 0 8 0 4 192
      masks003 masks012 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[192]!.signs[1]! = 1
    rw [holo_signs_code192]
    decide
  · exact Or.inl rfl

theorem holo_row_code192_index002 :
    HoloNaturalRow directData (192 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 192 2 1105 (sortPair 19 22) 1
  · change directData.holoMaps[192]!.pairNumbers[2]! = 1105
    rw [holo_numbers_code192]
    decide
  · exact row_decode_of_list_query directData 1105 (sortPair 19 22) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 19 22) 2 8 2 4 192
      masks019 masks022 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[192]!.signs[2]! = 1
    rw [holo_signs_code192]
    decide
  · exact Or.inl rfl

theorem holo_row_code192_index003 :
    HoloNaturalRow directData (192 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 192 3 1420 (sortPair 26 29) 1
  · change directData.holoMaps[192]!.pairNumbers[3]! = 1420
    rw [holo_numbers_code192]
    decide
  · exact row_decode_of_list_query directData 1420 (sortPair 26 29) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 26 29) 2 10 2 6 192
      masks026 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[192]!.signs[3]! = 1
    rw [holo_signs_code192]
    decide
  · exact Or.inl rfl

theorem holo_row_code192_index004 :
    HoloNaturalRow directData (192 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 192 4 1686 (sortPair 33 36) 1
  · change directData.holoMaps[192]!.pairNumbers[4]! = 1686
    rw [holo_numbers_code192]
    decide
  · exact row_decode_of_list_query directData 1686 (sortPair 33 36) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 33 36) 0 10 0 6 192
      masks033 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[192]!.signs[4]! = 1
    rw [holo_signs_code192]
    decide
  · exact Or.inl rfl

theorem holo_row_code192_index005 :
    HoloNaturalRow directData (192 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 192 5 1903 (sortPair 40 43) 1
  · change directData.holoMaps[192]!.pairNumbers[5]! = 1903
    rw [holo_numbers_code192]
    decide
  · exact row_decode_of_list_query directData 1903 (sortPair 40 43) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 40 43) 1 8 1 4 192
      masks040 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[192]!.signs[5]! = 1
    rw [holo_signs_code192]
    decide
  · exact Or.inl rfl

theorem holo_row_code192_index006 :
    HoloNaturalRow directData (192 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 192 6 2128 (sortPair 50 53) 1
  · change directData.holoMaps[192]!.pairNumbers[6]! = 2128
    rw [holo_numbers_code192]
    decide
  · exact row_decode_of_list_query directData 2128 (sortPair 50 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 50 53) 1 9 1 5 192
      masks050 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[192]!.signs[6]! = 1
    rw [holo_signs_code192]
    decide
  · exact Or.inl rfl

theorem holo_row_code192_index007 :
    HoloNaturalRow directData (192 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 192 7 2253 (sortPair 60 63) 1
  · change directData.holoMaps[192]!.pairNumbers[7]! = 2253
    rw [holo_numbers_code192]
    decide
  · exact row_decode_of_list_query directData 2253 (sortPair 60 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 60 63) 0 9 0 5 192
      masks060 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[192]!.signs[7]! = 1
    rw [holo_signs_code192]
    decide
  · exact Or.inl rfl

theorem holo_row_code192_index008 :
    HoloNaturalRow directData (192 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 192 8 144 (sortPair 2 13) (-1)
  · change directData.holoMaps[192]!.pairNumbers[8]! = 144
    rw [holo_numbers_code192]
    decide
  · exact row_decode_of_list_query directData 144 (sortPair 2 13) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 13) 8 8 8 4 192
      masks002 masks013 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[192]!.signs[8]! = (-1)
    rw [holo_signs_code192]
    decide
  · exact Or.inr rfl

theorem holo_row_code192_index009 :
    HoloNaturalRow directData (192 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 192 9 80 (sortPair 1 14) (-1)
  · change directData.holoMaps[192]!.pairNumbers[9]! = 80
    rw [holo_numbers_code192]
    decide
  · exact row_decode_of_list_query directData 80 (sortPair 1 14) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 14) 8 0 8 12 192
      masks001 masks014 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[192]!.signs[9]! = (-1)
    rw [holo_signs_code192]
    decide
  · exact Or.inr rfl

theorem holo_row_code192_index010 :
    HoloNaturalRow directData (192 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 192 10 449 (sortPair 7 8) (-1)
  · change directData.holoMaps[192]!.pairNumbers[10]! = 449
    rw [holo_numbers_code192]
    decide
  · exact row_decode_of_list_query directData 449 (sortPair 7 8) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 8) 4 8 4 4 192
      masks007 masks008 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[192]!.signs[10]! = (-1)
    rw [holo_signs_code192]
    decide
  · exact Or.inr rfl

theorem holo_row_code192_index011 :
    HoloNaturalRow directData (192 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 192 11 269 (sortPair 4 11) (-1)
  · change directData.holoMaps[192]!.pairNumbers[11]! = 269
    rw [holo_numbers_code192]
    decide
  · exact row_decode_of_list_query directData 269 (sortPair 4 11) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 11) 4 0 4 12 192
      masks004 masks011 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[192]!.signs[11]! = (-1)
    rw [holo_signs_code192]
    decide
  · exact Or.inr rfl

theorem holo_row_code192_index012 :
    HoloNaturalRow directData (192 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 192 12 330 (sortPair 5 10) 1
  · change directData.holoMaps[192]!.pairNumbers[12]! = 330
    rw [holo_numbers_code192]
    decide
  · exact row_decode_of_list_query directData 330 (sortPair 5 10) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 10) 12 0 12 12 192
      masks005 masks010 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[192]!.signs[12]! = 1
    rw [holo_signs_code192]
    decide
  · exact Or.inl rfl

theorem holo_row_code192_index013 :
    HoloNaturalRow directData (192 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 192 13 390 (sortPair 6 9) 1
  · change directData.holoMaps[192]!.pairNumbers[13]! = 390
    rw [holo_numbers_code192]
    decide
  · exact row_decode_of_list_query directData 390 (sortPair 6 9) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 9) 12 8 12 4 192
      masks006 masks009 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[192]!.signs[13]! = 1
    rw [holo_signs_code192]
    decide
  · exact Or.inl rfl

theorem holo_rows_code192 :
    ∀ i : Fin ((holoCoordinates directData).gram 192).dimension,
      HoloRowSound directData (192 : Fin 256) i := by
  apply holo_rows_of_natural directData 192 14 holo_dimension_code192
  intro j
  fin_cases j
  · exact holo_row_code192_index000
  · exact holo_row_code192_index001
  · exact holo_row_code192_index002
  · exact holo_row_code192_index003
  · exact holo_row_code192_index004
  · exact holo_row_code192_index005
  · exact holo_row_code192_index006
  · exact holo_row_code192_index007
  · exact holo_row_code192_index008
  · exact holo_row_code192_index009
  · exact holo_row_code192_index010
  · exact holo_row_code192_index011
  · exact holo_row_code192_index012
  · exact holo_row_code192_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data
