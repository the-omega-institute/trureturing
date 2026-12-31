/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/HoloCode170/Rows000To013
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code170 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/HoloCode170/Rows000To013.holo_rows_code170
   digest: Exact holo_rows_code170 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes160Data.Code170Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code170_index000 :
    HoloNaturalRow directData (170 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 170 0 25 (sortPair 0 25) 1
  · change directData.holoMaps[170]!.pairNumbers[0]! = 25
    rw [holo_numbers_code170]
    decide
  · exact row_decode_of_list_query directData 25 (sortPair 0 25) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 25) 0 0 10 10 170
      masks000 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[170]!.signs[0]! = 1
    rw [holo_signs_code170]
    decide
  · exact Or.inl rfl

theorem holo_row_code170_index001 :
    HoloNaturalRow directData (170 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 170 1 154 (sortPair 2 23) 1
  · change directData.holoMaps[170]!.pairNumbers[1]! = 154
    rw [holo_numbers_code170]
    decide
  · exact row_decode_of_list_query directData 154 (sortPair 2 23) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 23) 8 8 2 2 170
      masks002 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[170]!.signs[1]! = 1
    rw [holo_signs_code170]
    decide
  · exact Or.inl rfl

theorem holo_row_code170_index002 :
    HoloNaturalRow directData (170 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 170 2 408 (sortPair 6 27) 1
  · change directData.holoMaps[170]!.pairNumbers[2]! = 408
    rw [holo_numbers_code170]
    decide
  · exact row_decode_of_list_query directData 408 (sortPair 6 27) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 27) 12 8 6 2 170
      masks006 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[170]!.signs[2]! = 1
    rw [holo_signs_code170]
    decide
  · exact Or.inl rfl

theorem holo_row_code170_index003 :
    HoloNaturalRow directData (170 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 170 3 643 (sortPair 10 28) 1
  · change directData.holoMaps[170]!.pairNumbers[3]! = 643
    rw [holo_numbers_code170]
    decide
  · exact row_decode_of_list_query directData 643 (sortPair 10 28) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 28) 12 12 6 6 170
      masks010 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[170]!.signs[3]! = 1
    rw [holo_signs_code170]
    decide
  · exact Or.inl rfl

theorem holo_row_code170_index004 :
    HoloNaturalRow directData (170 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 170 4 862 (sortPair 14 29) 1
  · change directData.holoMaps[170]!.pairNumbers[4]! = 862
    rw [holo_numbers_code170]
    decide
  · exact row_decode_of_list_query directData 862 (sortPair 14 29) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 29) 8 12 2 6 170
      masks014 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[170]!.signs[4]! = 1
    rw [holo_signs_code170]
    decide
  · exact Or.inl rfl

theorem holo_row_code170_index005 :
    HoloNaturalRow directData (170 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 170 5 1878 (sortPair 39 45) 1
  · change directData.holoMaps[170]!.pairNumbers[5]! = 1878
    rw [holo_numbers_code170]
    decide
  · exact row_decode_of_list_query directData 1878 (sortPair 39 45) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 39 45) 9 8 3 2 170
      masks039 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[170]!.signs[5]! = 1
    rw [holo_signs_code170]
    decide
  · exact Or.inl rfl

theorem holo_row_code170_index006 :
    HoloNaturalRow directData (170 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 170 6 2113 (sortPair 49 55) 1
  · change directData.holoMaps[170]!.pairNumbers[6]! = 2113
    rw [holo_numbers_code170]
    decide
  · exact row_decode_of_list_query directData 2113 (sortPair 49 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 49 55) 9 9 3 3 170
      masks049 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[170]!.signs[6]! = 1
    rw [holo_signs_code170]
    decide
  · exact Or.inl rfl

theorem holo_row_code170_index007 :
    HoloNaturalRow directData (170 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 170 7 2248 (sortPair 59 65) 1
  · change directData.holoMaps[170]!.pairNumbers[7]! = 2248
    rw [holo_numbers_code170]
    decide
  · exact row_decode_of_list_query directData 2248 (sortPair 59 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 59 65) 8 9 2 3 170
      masks059 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[170]!.signs[7]! = 1
    rw [holo_signs_code170]
    decide
  · exact Or.inl rfl

theorem holo_row_code170_index008 :
    HoloNaturalRow directData (170 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 170 8 92 (sortPair 1 26) (-1)
  · change directData.holoMaps[170]!.pairNumbers[8]! = 92
    rw [holo_numbers_code170]
    decide
  · exact row_decode_of_list_query directData 92 (sortPair 1 26) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 26) 8 0 2 10 170
      masks001 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[170]!.signs[8]! = (-1)
    rw [holo_signs_code170]
    decide
  · exact Or.inr rfl

theorem holo_row_code170_index009 :
    HoloNaturalRow directData (170 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 170 9 219 (sortPair 3 24) (-1)
  · change directData.holoMaps[170]!.pairNumbers[9]! = 219
    rw [holo_numbers_code170]
    decide
  · exact row_decode_of_list_query directData 219 (sortPair 3 24) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 24) 0 8 10 2 170
      masks003 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[170]!.signs[9]! = (-1)
    rw [holo_signs_code170]
    decide
  · exact Or.inr rfl

theorem holo_row_code170_index010 :
    HoloNaturalRow directData (170 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 170 10 968 (sortPair 16 32) (-1)
  · change directData.holoMaps[170]!.pairNumbers[10]! = 968
    rw [holo_numbers_code170]
    decide
  · exact row_decode_of_list_query directData 968 (sortPair 16 32) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 16 32) 2 0 8 10 170
      masks016 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[170]!.signs[10]! = (-1)
    rw [holo_signs_code170]
    decide
  · exact Or.inr rfl

theorem holo_row_code170_index011 :
    HoloNaturalRow directData (170 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 170 11 1065 (sortPair 18 30) (-1)
  · change directData.holoMaps[170]!.pairNumbers[11]! = 1065
    rw [holo_numbers_code170]
    decide
  · exact row_decode_of_list_query directData 1065 (sortPair 18 30) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 18 30) 10 8 0 2 170
      masks018 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[170]!.signs[11]! = (-1)
    rw [holo_signs_code170]
    decide
  · exact Or.inr rfl

theorem holo_row_code170_index012 :
    HoloNaturalRow directData (170 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 170 12 1019 (sortPair 17 33) 1
  · change directData.holoMaps[170]!.pairNumbers[12]! = 1019
    rw [holo_numbers_code170]
    decide
  · exact row_decode_of_list_query directData 1019 (sortPair 17 33) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 17 33) 10 0 0 10 170
      masks017 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[170]!.signs[12]! = 1
    rw [holo_signs_code170]
    decide
  · exact Or.inl rfl

theorem holo_row_code170_index013 :
    HoloNaturalRow directData (170 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 170 13 1114 (sortPair 19 31) 1
  · change directData.holoMaps[170]!.pairNumbers[13]! = 1114
    rw [holo_numbers_code170]
    decide
  · exact row_decode_of_list_query directData 1114 (sortPair 19 31) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 19 31) 2 8 8 2 170
      masks019 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[170]!.signs[13]! = 1
    rw [holo_signs_code170]
    decide
  · exact Or.inl rfl

theorem holo_rows_code170 :
    ∀ i : Fin ((holoCoordinates directData).gram 170).dimension,
      HoloRowSound directData (170 : Fin 256) i := by
  apply holo_rows_of_natural directData 170 14 holo_dimension_code170
  intro j
  fin_cases j
  · exact holo_row_code170_index000
  · exact holo_row_code170_index001
  · exact holo_row_code170_index002
  · exact holo_row_code170_index003
  · exact holo_row_code170_index004
  · exact holo_row_code170_index005
  · exact holo_row_code170_index006
  · exact holo_row_code170_index007
  · exact holo_row_code170_index008
  · exact holo_row_code170_index009
  · exact holo_row_code170_index010
  · exact holo_row_code170_index011
  · exact holo_row_code170_index012
  · exact holo_row_code170_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data
