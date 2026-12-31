/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/HoloCode160/Rows000To013
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code160 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/HoloCode160/Rows000To013.holo_rows_code160
   digest: Exact holo_rows_code160 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes160Data.Code160Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code160_index000 :
    HoloNaturalRow directData (160 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 160 0 33 (sortPair 0 33) 1
  · change directData.holoMaps[160]!.pairNumbers[0]! = 33
    rw [holo_numbers_code160]
    decide
  · exact row_decode_of_list_query directData 33 (sortPair 0 33) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 33) 0 0 0 10 160
      masks000 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[160]!.signs[0]! = 1
    rw [holo_signs_code160]
    decide
  · exact Or.inl rfl

theorem holo_row_code160_index001 :
    HoloNaturalRow directData (160 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 160 1 225 (sortPair 3 30) 1
  · change directData.holoMaps[160]!.pairNumbers[1]! = 225
    rw [holo_numbers_code160]
    decide
  · exact row_decode_of_list_query directData 225 (sortPair 3 30) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 30) 0 8 0 2 160
      masks003 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[160]!.signs[1]! = 1
    rw [holo_signs_code160]
    decide
  · exact Or.inl rfl

theorem holo_row_code160_index002 :
    HoloNaturalRow directData (160 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 160 2 475 (sortPair 7 34) 1
  · change directData.holoMaps[160]!.pairNumbers[2]! = 475
    rw [holo_numbers_code160]
    decide
  · exact row_decode_of_list_query directData 475 (sortPair 7 34) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 34) 4 8 4 2 160
      masks007 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[160]!.signs[2]! = 1
    rw [holo_signs_code160]
    decide
  · exact Or.inl rfl

theorem holo_row_code160_index003 :
    HoloNaturalRow directData (160 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 160 3 706 (sortPair 11 35) 1
  · change directData.holoMaps[160]!.pairNumbers[3]! = 706
    rw [holo_numbers_code160]
    decide
  · exact row_decode_of_list_query directData 706 (sortPair 11 35) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 35) 4 12 4 6 160
      masks011 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[160]!.signs[3]! = 1
    rw [holo_signs_code160]
    decide
  · exact Or.inl rfl

theorem holo_row_code160_index004 :
    HoloNaturalRow directData (160 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 160 4 921 (sortPair 15 36) 1
  · change directData.holoMaps[160]!.pairNumbers[4]! = 921
    rw [holo_numbers_code160]
    decide
  · exact row_decode_of_list_query directData 921 (sortPair 15 36) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 36) 0 12 0 6 160
      masks015 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[160]!.signs[4]! = 1
    rw [holo_signs_code160]
    decide
  · exact Or.inl rfl

theorem holo_row_code160_index005 :
    HoloNaturalRow directData (160 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 160 5 1906 (sortPair 40 46) 1
  · change directData.holoMaps[160]!.pairNumbers[5]! = 1906
    rw [holo_numbers_code160]
    decide
  · exact row_decode_of_list_query directData 1906 (sortPair 40 46) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 40 46) 1 8 1 2 160
      masks040 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[160]!.signs[5]! = 1
    rw [holo_signs_code160]
    decide
  · exact Or.inl rfl

theorem holo_row_code160_index006 :
    HoloNaturalRow directData (160 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 160 6 2131 (sortPair 50 56) 1
  · change directData.holoMaps[160]!.pairNumbers[6]! = 2131
    rw [holo_numbers_code160]
    decide
  · exact row_decode_of_list_query directData 2131 (sortPair 50 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 50 56) 1 9 1 3 160
      masks050 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[160]!.signs[6]! = 1
    rw [holo_signs_code160]
    decide
  · exact Or.inl rfl

theorem holo_row_code160_index007 :
    HoloNaturalRow directData (160 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 160 7 2256 (sortPair 60 66) 1
  · change directData.holoMaps[160]!.pairNumbers[7]! = 2256
    rw [holo_numbers_code160]
    decide
  · exact row_decode_of_list_query directData 2256 (sortPair 60 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 60 66) 0 9 0 3 160
      masks060 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[160]!.signs[7]! = 1
    rw [holo_signs_code160]
    decide
  · exact Or.inl rfl

theorem holo_row_code160_index008 :
    HoloNaturalRow directData (160 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 160 8 162 (sortPair 2 31) (-1)
  · change directData.holoMaps[160]!.pairNumbers[8]! = 162
    rw [holo_numbers_code160]
    decide
  · exact row_decode_of_list_query directData 162 (sortPair 2 31) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 31) 8 8 8 2 160
      masks002 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[160]!.signs[8]! = (-1)
    rw [holo_signs_code160]
    decide
  · exact Or.inr rfl

theorem holo_row_code160_index009 :
    HoloNaturalRow directData (160 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 160 9 98 (sortPair 1 32) (-1)
  · change directData.holoMaps[160]!.pairNumbers[9]! = 98
    rw [holo_numbers_code160]
    decide
  · exact row_decode_of_list_query directData 98 (sortPair 1 32) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 32) 8 0 8 10 160
      masks001 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[160]!.signs[9]! = (-1)
    rw [holo_signs_code160]
    decide
  · exact Or.inr rfl

theorem holo_row_code160_index010 :
    HoloNaturalRow directData (160 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 160 10 1106 (sortPair 19 23) (-1)
  · change directData.holoMaps[160]!.pairNumbers[10]! = 1106
    rw [holo_numbers_code160]
    decide
  · exact row_decode_of_list_query directData 1106 (sortPair 19 23) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 19 23) 2 8 2 2 160
      masks019 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[160]!.signs[10]! = (-1)
    rw [holo_signs_code160]
    decide
  · exact Or.inr rfl

theorem holo_row_code160_index011 :
    HoloNaturalRow directData (160 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 160 11 962 (sortPair 16 26) (-1)
  · change directData.holoMaps[160]!.pairNumbers[11]! = 962
    rw [holo_numbers_code160]
    decide
  · exact row_decode_of_list_query directData 962 (sortPair 16 26) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 16 26) 2 0 2 10 160
      masks016 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[160]!.signs[11]! = (-1)
    rw [holo_signs_code160]
    decide
  · exact Or.inr rfl

theorem holo_row_code160_index012 :
    HoloNaturalRow directData (160 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 160 12 1011 (sortPair 17 25) 1
  · change directData.holoMaps[160]!.pairNumbers[12]! = 1011
    rw [holo_numbers_code160]
    decide
  · exact row_decode_of_list_query directData 1011 (sortPair 17 25) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 17 25) 10 0 10 10 160
      masks017 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[160]!.signs[12]! = 1
    rw [holo_signs_code160]
    decide
  · exact Or.inl rfl

theorem holo_row_code160_index013 :
    HoloNaturalRow directData (160 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 160 13 1059 (sortPair 18 24) 1
  · change directData.holoMaps[160]!.pairNumbers[13]! = 1059
    rw [holo_numbers_code160]
    decide
  · exact row_decode_of_list_query directData 1059 (sortPair 18 24) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 18 24) 10 8 10 2 160
      masks018 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[160]!.signs[13]! = 1
    rw [holo_signs_code160]
    decide
  · exact Or.inl rfl

theorem holo_rows_code160 :
    ∀ i : Fin ((holoCoordinates directData).gram 160).dimension,
      HoloRowSound directData (160 : Fin 256) i := by
  apply holo_rows_of_natural directData 160 14 holo_dimension_code160
  intro j
  fin_cases j
  · exact holo_row_code160_index000
  · exact holo_row_code160_index001
  · exact holo_row_code160_index002
  · exact holo_row_code160_index003
  · exact holo_row_code160_index004
  · exact holo_row_code160_index005
  · exact holo_row_code160_index006
  · exact holo_row_code160_index007
  · exact holo_row_code160_index008
  · exact holo_row_code160_index009
  · exact holo_row_code160_index010
  · exact holo_row_code160_index011
  · exact holo_row_code160_index012
  · exact holo_row_code160_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data
