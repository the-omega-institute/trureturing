/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/HoloCode196/Rows000To013
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code196 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/HoloCode196/Rows000To013.holo_rows_code196
   digest: Exact holo_rows_code196 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes192Data.Code196Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code196_index000 :
    HoloNaturalRow directData (196 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 196 0 11 (sortPair 0 11) 1
  · change directData.holoMaps[196]!.pairNumbers[0]! = 11
    rw [holo_numbers_code196]
    decide
  · exact row_decode_of_list_query directData 11 (sortPair 0 11) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 11) 0 0 4 12 196
      masks000 masks011 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[196]!.signs[0]! = 1
    rw [holo_signs_code196]
    decide
  · exact Or.inl rfl

theorem holo_row_code196_index001 :
    HoloNaturalRow directData (196 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 196 1 203 (sortPair 3 8) 1
  · change directData.holoMaps[196]!.pairNumbers[1]! = 203
    rw [holo_numbers_code196]
    decide
  · exact row_decode_of_list_query directData 203 (sortPair 3 8) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 8) 0 8 4 4 196
      masks003 masks008 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[196]!.signs[1]! = 1
    rw [holo_signs_code196]
    decide
  · exact Or.inl rfl

theorem holo_row_code196_index002 :
    HoloNaturalRow directData (196 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 196 2 1104 (sortPair 19 21) 1
  · change directData.holoMaps[196]!.pairNumbers[2]! = 1104
    rw [holo_numbers_code196]
    decide
  · exact row_decode_of_list_query directData 1104 (sortPair 19 21) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 19 21) 2 8 6 4 196
      masks019 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[196]!.signs[2]! = 1
    rw [holo_signs_code196]
    decide
  · exact Or.inl rfl

theorem holo_row_code196_index003 :
    HoloNaturalRow directData (196 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 196 3 1419 (sortPair 26 28) 1
  · change directData.holoMaps[196]!.pairNumbers[3]! = 1419
    rw [holo_numbers_code196]
    decide
  · exact row_decode_of_list_query directData 1419 (sortPair 26 28) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 26 28) 2 10 6 6 196
      masks026 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[196]!.signs[3]! = 1
    rw [holo_signs_code196]
    decide
  · exact Or.inl rfl

theorem holo_row_code196_index004 :
    HoloNaturalRow directData (196 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 196 4 1685 (sortPair 33 35) 1
  · change directData.holoMaps[196]!.pairNumbers[4]! = 1685
    rw [holo_numbers_code196]
    decide
  · exact row_decode_of_list_query directData 1685 (sortPair 33 35) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 33 35) 0 10 4 6 196
      masks033 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[196]!.signs[4]! = 1
    rw [holo_signs_code196]
    decide
  · exact Or.inl rfl

theorem holo_row_code196_index005 :
    HoloNaturalRow directData (196 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 196 5 1902 (sortPair 40 42) 1
  · change directData.holoMaps[196]!.pairNumbers[5]! = 1902
    rw [holo_numbers_code196]
    decide
  · exact row_decode_of_list_query directData 1902 (sortPair 40 42) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 40 42) 1 8 5 4 196
      masks040 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[196]!.signs[5]! = 1
    rw [holo_signs_code196]
    decide
  · exact Or.inl rfl

theorem holo_row_code196_index006 :
    HoloNaturalRow directData (196 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 196 6 2127 (sortPair 50 52) 1
  · change directData.holoMaps[196]!.pairNumbers[6]! = 2127
    rw [holo_numbers_code196]
    decide
  · exact row_decode_of_list_query directData 2127 (sortPair 50 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 50 52) 1 9 5 5 196
      masks050 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[196]!.signs[6]! = 1
    rw [holo_signs_code196]
    decide
  · exact Or.inl rfl

theorem holo_row_code196_index007 :
    HoloNaturalRow directData (196 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 196 7 2252 (sortPair 60 62) 1
  · change directData.holoMaps[196]!.pairNumbers[7]! = 2252
    rw [holo_numbers_code196]
    decide
  · exact row_decode_of_list_query directData 2252 (sortPair 60 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 60 62) 0 9 4 5 196
      masks060 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[196]!.signs[7]! = 1
    rw [holo_signs_code196]
    decide
  · exact Or.inl rfl

theorem holo_row_code196_index008 :
    HoloNaturalRow directData (196 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 196 8 140 (sortPair 2 9) (-1)
  · change directData.holoMaps[196]!.pairNumbers[8]! = 140
    rw [holo_numbers_code196]
    decide
  · exact row_decode_of_list_query directData 140 (sortPair 2 9) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 9) 8 8 12 4 196
      masks002 masks009 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[196]!.signs[8]! = (-1)
    rw [holo_signs_code196]
    decide
  · exact Or.inr rfl

theorem holo_row_code196_index009 :
    HoloNaturalRow directData (196 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 196 9 76 (sortPair 1 10) (-1)
  · change directData.holoMaps[196]!.pairNumbers[9]! = 76
    rw [holo_numbers_code196]
    decide
  · exact row_decode_of_list_query directData 76 (sortPair 1 10) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 10) 8 0 12 12 196
      masks001 masks010 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[196]!.signs[9]! = (-1)
    rw [holo_signs_code196]
    decide
  · exact Or.inr rfl

theorem holo_row_code196_index010 :
    HoloNaturalRow directData (196 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 196 10 273 (sortPair 4 15) (-1)
  · change directData.holoMaps[196]!.pairNumbers[10]! = 273
    rw [holo_numbers_code196]
    decide
  · exact row_decode_of_list_query directData 273 (sortPair 4 15) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 15) 4 0 0 12 196
      masks004 masks015 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[196]!.signs[10]! = (-1)
    rw [holo_signs_code196]
    decide
  · exact Or.inr rfl

theorem holo_row_code196_index011 :
    HoloNaturalRow directData (196 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 196 11 453 (sortPair 7 12) (-1)
  · change directData.holoMaps[196]!.pairNumbers[11]! = 453
    rw [holo_numbers_code196]
    decide
  · exact row_decode_of_list_query directData 453 (sortPair 7 12) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 12) 4 8 0 4 196
      masks007 masks012 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[196]!.signs[11]! = (-1)
    rw [holo_signs_code196]
    decide
  · exact Or.inr rfl

theorem holo_row_code196_index012 :
    HoloNaturalRow directData (196 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 196 12 394 (sortPair 6 13) 1
  · change directData.holoMaps[196]!.pairNumbers[12]! = 394
    rw [holo_numbers_code196]
    decide
  · exact row_decode_of_list_query directData 394 (sortPair 6 13) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 13) 12 8 8 4 196
      masks006 masks013 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[196]!.signs[12]! = 1
    rw [holo_signs_code196]
    decide
  · exact Or.inl rfl

theorem holo_row_code196_index013 :
    HoloNaturalRow directData (196 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 196 13 334 (sortPair 5 14) 1
  · change directData.holoMaps[196]!.pairNumbers[13]! = 334
    rw [holo_numbers_code196]
    decide
  · exact row_decode_of_list_query directData 334 (sortPair 5 14) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 14) 12 0 8 12 196
      masks005 masks014 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[196]!.signs[13]! = 1
    rw [holo_signs_code196]
    decide
  · exact Or.inl rfl

theorem holo_rows_code196 :
    ∀ i : Fin ((holoCoordinates directData).gram 196).dimension,
      HoloRowSound directData (196 : Fin 256) i := by
  apply holo_rows_of_natural directData 196 14 holo_dimension_code196
  intro j
  fin_cases j
  · exact holo_row_code196_index000
  · exact holo_row_code196_index001
  · exact holo_row_code196_index002
  · exact holo_row_code196_index003
  · exact holo_row_code196_index004
  · exact holo_row_code196_index005
  · exact holo_row_code196_index006
  · exact holo_row_code196_index007
  · exact holo_row_code196_index008
  · exact holo_row_code196_index009
  · exact holo_row_code196_index010
  · exact holo_row_code196_index011
  · exact holo_row_code196_index012
  · exact holo_row_code196_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data
