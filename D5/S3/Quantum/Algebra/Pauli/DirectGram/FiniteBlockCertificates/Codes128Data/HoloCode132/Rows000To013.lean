/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/HoloCode132/Rows000To013
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code132 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/HoloCode132/Rows000To013.holo_rows_code132
   digest: Exact holo_rows_code132 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes128Data.Code132Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code132_index000 :
    HoloNaturalRow directData (132 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 132 0 7 (sortPair 0 7) 1
  · change directData.holoMaps[132]!.pairNumbers[0]! = 7
    rw [holo_numbers_code132]
    decide
  · exact row_decode_of_list_query directData 7 (sortPair 0 7) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 7) 0 0 4 8 132
      masks000 masks007 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[132]!.signs[0]! = 1
    rw [holo_signs_code132]
    decide
  · exact Or.inl rfl

theorem holo_row_code132_index001 :
    HoloNaturalRow directData (132 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 132 1 199 (sortPair 3 4) 1
  · change directData.holoMaps[132]!.pairNumbers[1]! = 199
    rw [holo_numbers_code132]
    decide
  · exact row_decode_of_list_query directData 199 (sortPair 3 4) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 4) 0 8 4 0 132
      masks003 masks004 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[132]!.signs[1]! = 1
    rw [holo_signs_code132]
    decide
  · exact Or.inl rfl

theorem holo_row_code132_index002 :
    HoloNaturalRow directData (132 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 132 2 1103 (sortPair 19 20) 1
  · change directData.holoMaps[132]!.pairNumbers[2]! = 1103
    rw [holo_numbers_code132]
    decide
  · exact row_decode_of_list_query directData 1103 (sortPair 19 20) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 19 20) 2 8 6 0 132
      masks019 masks020 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[132]!.signs[2]! = 1
    rw [holo_signs_code132]
    decide
  · exact Or.inl rfl

theorem holo_row_code132_index003 :
    HoloNaturalRow directData (132 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 132 3 1418 (sortPair 26 27) 1
  · change directData.holoMaps[132]!.pairNumbers[3]! = 1418
    rw [holo_numbers_code132]
    decide
  · exact row_decode_of_list_query directData 1418 (sortPair 26 27) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 26 27) 2 10 6 2 132
      masks026 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[132]!.signs[3]! = 1
    rw [holo_signs_code132]
    decide
  · exact Or.inl rfl

theorem holo_row_code132_index004 :
    HoloNaturalRow directData (132 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 132 4 1684 (sortPair 33 34) 1
  · change directData.holoMaps[132]!.pairNumbers[4]! = 1684
    rw [holo_numbers_code132]
    decide
  · exact row_decode_of_list_query directData 1684 (sortPair 33 34) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 33 34) 0 10 4 2 132
      masks033 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[132]!.signs[4]! = 1
    rw [holo_signs_code132]
    decide
  · exact Or.inl rfl

theorem holo_row_code132_index005 :
    HoloNaturalRow directData (132 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 132 5 1901 (sortPair 40 41) 1
  · change directData.holoMaps[132]!.pairNumbers[5]! = 1901
    rw [holo_numbers_code132]
    decide
  · exact row_decode_of_list_query directData 1901 (sortPair 40 41) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 40 41) 1 8 5 0 132
      masks040 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[132]!.signs[5]! = 1
    rw [holo_signs_code132]
    decide
  · exact Or.inl rfl

theorem holo_row_code132_index006 :
    HoloNaturalRow directData (132 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 132 6 2126 (sortPair 50 51) 1
  · change directData.holoMaps[132]!.pairNumbers[6]! = 2126
    rw [holo_numbers_code132]
    decide
  · exact row_decode_of_list_query directData 2126 (sortPair 50 51) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 50 51) 1 9 5 1 132
      masks050 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[132]!.signs[6]! = 1
    rw [holo_signs_code132]
    decide
  · exact Or.inl rfl

theorem holo_row_code132_index007 :
    HoloNaturalRow directData (132 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 132 7 2251 (sortPair 60 61) 1
  · change directData.holoMaps[132]!.pairNumbers[7]! = 2251
    rw [holo_numbers_code132]
    decide
  · exact row_decode_of_list_query directData 2251 (sortPair 60 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 60 61) 0 9 4 1 132
      masks060 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[132]!.signs[7]! = 1
    rw [holo_signs_code132]
    decide
  · exact Or.inl rfl

theorem holo_row_code132_index008 :
    HoloNaturalRow directData (132 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 132 8 136 (sortPair 2 5) (-1)
  · change directData.holoMaps[132]!.pairNumbers[8]! = 136
    rw [holo_numbers_code132]
    decide
  · exact row_decode_of_list_query directData 136 (sortPair 2 5) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 5) 8 8 12 0 132
      masks002 masks005 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[132]!.signs[8]! = (-1)
    rw [holo_signs_code132]
    decide
  · exact Or.inr rfl

theorem holo_row_code132_index009 :
    HoloNaturalRow directData (132 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 132 9 72 (sortPair 1 6) (-1)
  · change directData.holoMaps[132]!.pairNumbers[9]! = 72
    rw [holo_numbers_code132]
    decide
  · exact row_decode_of_list_query directData 72 (sortPair 1 6) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 6) 8 0 12 8 132
      masks001 masks006 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[132]!.signs[9]! = (-1)
    rw [holo_signs_code132]
    decide
  · exact Or.inr rfl

theorem holo_row_code132_index010 :
    HoloNaturalRow directData (132 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 132 10 515 (sortPair 8 15) 1
  · change directData.holoMaps[132]!.pairNumbers[10]! = 515
    rw [holo_numbers_code132]
    decide
  · exact row_decode_of_list_query directData 515 (sortPair 8 15) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 8 15) 4 4 0 12 132
      masks008 masks015 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[132]!.signs[10]! = 1
    rw [holo_signs_code132]
    decide
  · exact Or.inl rfl

theorem holo_row_code132_index011 :
    HoloNaturalRow directData (132 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 132 11 683 (sortPair 11 12) 1
  · change directData.holoMaps[132]!.pairNumbers[11]! = 683
    rw [holo_numbers_code132]
    decide
  · exact row_decode_of_list_query directData 683 (sortPair 11 12) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 12) 4 12 0 4 132
      masks011 masks012 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[132]!.signs[11]! = 1
    rw [holo_signs_code132]
    decide
  · exact Or.inl rfl

theorem holo_row_code132_index012 :
    HoloNaturalRow directData (132 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 132 12 628 (sortPair 10 13) (-1)
  · change directData.holoMaps[132]!.pairNumbers[12]! = 628
    rw [holo_numbers_code132]
    decide
  · exact row_decode_of_list_query directData 628 (sortPair 10 13) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 13) 12 12 8 4 132
      masks010 masks013 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[132]!.signs[12]! = (-1)
    rw [holo_signs_code132]
    decide
  · exact Or.inr rfl

theorem holo_row_code132_index013 :
    HoloNaturalRow directData (132 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 132 13 572 (sortPair 9 14) (-1)
  · change directData.holoMaps[132]!.pairNumbers[13]! = 572
    rw [holo_numbers_code132]
    decide
  · exact row_decode_of_list_query directData 572 (sortPair 9 14) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 9 14) 12 4 8 12 132
      masks009 masks014 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[132]!.signs[13]! = (-1)
    rw [holo_signs_code132]
    decide
  · exact Or.inr rfl

theorem holo_rows_code132 :
    ∀ i : Fin ((holoCoordinates directData).gram 132).dimension,
      HoloRowSound directData (132 : Fin 256) i := by
  apply holo_rows_of_natural directData 132 14 holo_dimension_code132
  intro j
  fin_cases j
  · exact holo_row_code132_index000
  · exact holo_row_code132_index001
  · exact holo_row_code132_index002
  · exact holo_row_code132_index003
  · exact holo_row_code132_index004
  · exact holo_row_code132_index005
  · exact holo_row_code132_index006
  · exact holo_row_code132_index007
  · exact holo_row_code132_index008
  · exact holo_row_code132_index009
  · exact holo_row_code132_index010
  · exact holo_row_code132_index011
  · exact holo_row_code132_index012
  · exact holo_row_code132_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data
