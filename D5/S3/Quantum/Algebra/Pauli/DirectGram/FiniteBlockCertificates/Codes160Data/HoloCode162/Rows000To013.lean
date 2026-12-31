/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/HoloCode162/Rows000To013
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code162 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/HoloCode162/Rows000To013.holo_rows_code162
   digest: Exact holo_rows_code162 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes160Data.Code162Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code162_index000 :
    HoloNaturalRow directData (162 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 162 0 26 (sortPair 0 26) 1
  · change directData.holoMaps[162]!.pairNumbers[0]! = 26
    rw [holo_numbers_code162]
    decide
  · exact row_decode_of_list_query directData 26 (sortPair 0 26) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 26) 0 0 2 10 162
      masks000 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[162]!.signs[0]! = 1
    rw [holo_signs_code162]
    decide
  · exact Or.inl rfl

theorem holo_row_code162_index001 :
    HoloNaturalRow directData (162 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 162 1 218 (sortPair 3 23) 1
  · change directData.holoMaps[162]!.pairNumbers[1]! = 218
    rw [holo_numbers_code162]
    decide
  · exact row_decode_of_list_query directData 218 (sortPair 3 23) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 23) 0 8 2 2 162
      masks003 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[162]!.signs[1]! = 1
    rw [holo_signs_code162]
    decide
  · exact Or.inl rfl

theorem holo_row_code162_index002 :
    HoloNaturalRow directData (162 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 162 2 468 (sortPair 7 27) 1
  · change directData.holoMaps[162]!.pairNumbers[2]! = 468
    rw [holo_numbers_code162]
    decide
  · exact row_decode_of_list_query directData 468 (sortPair 7 27) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 27) 4 8 6 2 162
      masks007 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[162]!.signs[2]! = 1
    rw [holo_signs_code162]
    decide
  · exact Or.inl rfl

theorem holo_row_code162_index003 :
    HoloNaturalRow directData (162 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 162 3 699 (sortPair 11 28) 1
  · change directData.holoMaps[162]!.pairNumbers[3]! = 699
    rw [holo_numbers_code162]
    decide
  · exact row_decode_of_list_query directData 699 (sortPair 11 28) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 28) 4 12 6 6 162
      masks011 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[162]!.signs[3]! = 1
    rw [holo_signs_code162]
    decide
  · exact Or.inl rfl

theorem holo_row_code162_index004 :
    HoloNaturalRow directData (162 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 162 4 914 (sortPair 15 29) 1
  · change directData.holoMaps[162]!.pairNumbers[4]! = 914
    rw [holo_numbers_code162]
    decide
  · exact row_decode_of_list_query directData 914 (sortPair 15 29) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 29) 0 12 2 6 162
      masks015 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[162]!.signs[4]! = 1
    rw [holo_signs_code162]
    decide
  · exact Or.inl rfl

theorem holo_row_code162_index005 :
    HoloNaturalRow directData (162 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 162 5 1905 (sortPair 40 45) 1
  · change directData.holoMaps[162]!.pairNumbers[5]! = 1905
    rw [holo_numbers_code162]
    decide
  · exact row_decode_of_list_query directData 1905 (sortPair 40 45) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 40 45) 1 8 3 2 162
      masks040 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[162]!.signs[5]! = 1
    rw [holo_signs_code162]
    decide
  · exact Or.inl rfl

theorem holo_row_code162_index006 :
    HoloNaturalRow directData (162 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 162 6 2130 (sortPair 50 55) 1
  · change directData.holoMaps[162]!.pairNumbers[6]! = 2130
    rw [holo_numbers_code162]
    decide
  · exact row_decode_of_list_query directData 2130 (sortPair 50 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 50 55) 1 9 3 3 162
      masks050 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[162]!.signs[6]! = 1
    rw [holo_signs_code162]
    decide
  · exact Or.inl rfl

theorem holo_row_code162_index007 :
    HoloNaturalRow directData (162 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 162 7 2255 (sortPair 60 65) 1
  · change directData.holoMaps[162]!.pairNumbers[7]! = 2255
    rw [holo_numbers_code162]
    decide
  · exact row_decode_of_list_query directData 2255 (sortPair 60 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 60 65) 0 9 2 3 162
      masks060 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[162]!.signs[7]! = 1
    rw [holo_signs_code162]
    decide
  · exact Or.inl rfl

theorem holo_row_code162_index008 :
    HoloNaturalRow directData (162 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 162 8 155 (sortPair 2 24) (-1)
  · change directData.holoMaps[162]!.pairNumbers[8]! = 155
    rw [holo_numbers_code162]
    decide
  · exact row_decode_of_list_query directData 155 (sortPair 2 24) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 24) 8 8 10 2 162
      masks002 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[162]!.signs[8]! = (-1)
    rw [holo_signs_code162]
    decide
  · exact Or.inr rfl

theorem holo_row_code162_index009 :
    HoloNaturalRow directData (162 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 162 9 91 (sortPair 1 25) (-1)
  · change directData.holoMaps[162]!.pairNumbers[9]! = 91
    rw [holo_numbers_code162]
    decide
  · exact row_decode_of_list_query directData 91 (sortPair 1 25) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 25) 8 0 10 10 162
      masks001 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[162]!.signs[9]! = (-1)
    rw [holo_signs_code162]
    decide
  · exact Or.inr rfl

theorem holo_row_code162_index010 :
    HoloNaturalRow directData (162 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 162 10 969 (sortPair 16 33) (-1)
  · change directData.holoMaps[162]!.pairNumbers[10]! = 969
    rw [holo_numbers_code162]
    decide
  · exact row_decode_of_list_query directData 969 (sortPair 16 33) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 16 33) 2 0 0 10 162
      masks016 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[162]!.signs[10]! = (-1)
    rw [holo_signs_code162]
    decide
  · exact Or.inr rfl

theorem holo_row_code162_index011 :
    HoloNaturalRow directData (162 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 162 11 1113 (sortPair 19 30) (-1)
  · change directData.holoMaps[162]!.pairNumbers[11]! = 1113
    rw [holo_numbers_code162]
    decide
  · exact row_decode_of_list_query directData 1113 (sortPair 19 30) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 19 30) 2 8 0 2 162
      masks019 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[162]!.signs[11]! = (-1)
    rw [holo_signs_code162]
    decide
  · exact Or.inr rfl

theorem holo_row_code162_index012 :
    HoloNaturalRow directData (162 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 162 12 1066 (sortPair 18 31) 1
  · change directData.holoMaps[162]!.pairNumbers[12]! = 1066
    rw [holo_numbers_code162]
    decide
  · exact row_decode_of_list_query directData 1066 (sortPair 18 31) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 18 31) 10 8 8 2 162
      masks018 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[162]!.signs[12]! = 1
    rw [holo_signs_code162]
    decide
  · exact Or.inl rfl

theorem holo_row_code162_index013 :
    HoloNaturalRow directData (162 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 162 13 1018 (sortPair 17 32) 1
  · change directData.holoMaps[162]!.pairNumbers[13]! = 1018
    rw [holo_numbers_code162]
    decide
  · exact row_decode_of_list_query directData 1018 (sortPair 17 32) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 17 32) 10 0 8 10 162
      masks017 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[162]!.signs[13]! = 1
    rw [holo_signs_code162]
    decide
  · exact Or.inl rfl

theorem holo_rows_code162 :
    ∀ i : Fin ((holoCoordinates directData).gram 162).dimension,
      HoloRowSound directData (162 : Fin 256) i := by
  apply holo_rows_of_natural directData 162 14 holo_dimension_code162
  intro j
  fin_cases j
  · exact holo_row_code162_index000
  · exact holo_row_code162_index001
  · exact holo_row_code162_index002
  · exact holo_row_code162_index003
  · exact holo_row_code162_index004
  · exact holo_row_code162_index005
  · exact holo_row_code162_index006
  · exact holo_row_code162_index007
  · exact holo_row_code162_index008
  · exact holo_row_code162_index009
  · exact holo_row_code162_index010
  · exact holo_row_code162_index011
  · exact holo_row_code162_index012
  · exact holo_row_code162_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data
