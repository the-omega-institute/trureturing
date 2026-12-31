/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/HoloCode144/Rows000To013
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code144 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/HoloCode144/Rows000To013.holo_rows_code144
   digest: Exact holo_rows_code144 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes144Data.Code144Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code144_index000 :
    HoloNaturalRow directData (144 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 144 0 60 (sortPair 0 60) 1
  · change directData.holoMaps[144]!.pairNumbers[0]! = 60
    rw [holo_numbers_code144]
    decide
  · exact row_decode_of_list_query directData 60 (sortPair 0 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 60) 0 0 0 9 144
      masks000 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[144]!.signs[0]! = 1
    rw [holo_signs_code144]
    decide
  · exact Or.inl rfl

theorem holo_row_code144_index001 :
    HoloNaturalRow directData (144 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 144 1 252 (sortPair 3 57) 1
  · change directData.holoMaps[144]!.pairNumbers[1]! = 252
    rw [holo_numbers_code144]
    decide
  · exact row_decode_of_list_query directData 252 (sortPair 3 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 57) 0 8 0 1 144
      masks003 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[144]!.signs[1]! = 1
    rw [holo_signs_code144]
    decide
  · exact Or.inl rfl

theorem holo_row_code144_index002 :
    HoloNaturalRow directData (144 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 144 2 502 (sortPair 7 61) 1
  · change directData.holoMaps[144]!.pairNumbers[2]! = 502
    rw [holo_numbers_code144]
    decide
  · exact row_decode_of_list_query directData 502 (sortPair 7 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 61) 4 8 4 1 144
      masks007 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[144]!.signs[2]! = 1
    rw [holo_signs_code144]
    decide
  · exact Or.inl rfl

theorem holo_row_code144_index003 :
    HoloNaturalRow directData (144 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 144 3 733 (sortPair 11 62) 1
  · change directData.holoMaps[144]!.pairNumbers[3]! = 733
    rw [holo_numbers_code144]
    decide
  · exact row_decode_of_list_query directData 733 (sortPair 11 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 62) 4 12 4 5 144
      masks011 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[144]!.signs[3]! = 1
    rw [holo_signs_code144]
    decide
  · exact Or.inl rfl

theorem holo_row_code144_index004 :
    HoloNaturalRow directData (144 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 144 4 948 (sortPair 15 63) 1
  · change directData.holoMaps[144]!.pairNumbers[4]! = 948
    rw [holo_numbers_code144]
    decide
  · exact row_decode_of_list_query directData 948 (sortPair 15 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 63) 0 12 0 5 144
      masks015 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[144]!.signs[4]! = 1
    rw [holo_signs_code144]
    decide
  · exact Or.inl rfl

theorem holo_row_code144_index005 :
    HoloNaturalRow directData (144 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 144 5 1147 (sortPair 19 64) 1
  · change directData.holoMaps[144]!.pairNumbers[5]! = 1147
    rw [holo_numbers_code144]
    decide
  · exact row_decode_of_list_query directData 1147 (sortPair 19 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 19 64) 2 8 2 1 144
      masks019 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[144]!.signs[5]! = 1
    rw [holo_signs_code144]
    decide
  · exact Or.inl rfl

theorem holo_row_code144_index006 :
    HoloNaturalRow directData (144 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 144 6 1456 (sortPair 26 65) 1
  · change directData.holoMaps[144]!.pairNumbers[6]! = 1456
    rw [holo_numbers_code144]
    decide
  · exact row_decode_of_list_query directData 1456 (sortPair 26 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 26 65) 2 10 2 3 144
      masks026 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[144]!.signs[6]! = 1
    rw [holo_signs_code144]
    decide
  · exact Or.inl rfl

theorem holo_row_code144_index007 :
    HoloNaturalRow directData (144 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 144 7 1716 (sortPair 33 66) 1
  · change directData.holoMaps[144]!.pairNumbers[7]! = 1716
    rw [holo_numbers_code144]
    decide
  · exact row_decode_of_list_query directData 1716 (sortPair 33 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 33 66) 0 10 0 3 144
      masks033 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[144]!.signs[7]! = 1
    rw [holo_signs_code144]
    decide
  · exact Or.inl rfl

theorem holo_row_code144_index008 :
    HoloNaturalRow directData (144 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 144 8 189 (sortPair 2 58) (-1)
  · change directData.holoMaps[144]!.pairNumbers[8]! = 189
    rw [holo_numbers_code144]
    decide
  · exact row_decode_of_list_query directData 189 (sortPair 2 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 58) 8 8 8 1 144
      masks002 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[144]!.signs[8]! = (-1)
    rw [holo_signs_code144]
    decide
  · exact Or.inr rfl

theorem holo_row_code144_index009 :
    HoloNaturalRow directData (144 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 144 9 125 (sortPair 1 59) (-1)
  · change directData.holoMaps[144]!.pairNumbers[9]! = 125
    rw [holo_numbers_code144]
    decide
  · exact row_decode_of_list_query directData 125 (sortPair 1 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 59) 8 0 8 9 144
      masks001 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[144]!.signs[9]! = (-1)
    rw [holo_signs_code144]
    decide
  · exact Or.inr rfl

theorem holo_row_code144_index010 :
    HoloNaturalRow directData (144 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 144 10 1907 (sortPair 40 47) (-1)
  · change directData.holoMaps[144]!.pairNumbers[10]! = 1907
    rw [holo_numbers_code144]
    decide
  · exact row_decode_of_list_query directData 1907 (sortPair 40 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 40 47) 1 8 1 1 144
      masks040 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[144]!.signs[10]! = (-1)
    rw [holo_signs_code144]
    decide
  · exact Or.inr rfl

theorem holo_row_code144_index011 :
    HoloNaturalRow directData (144 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 144 11 1826 (sortPair 37 50) (-1)
  · change directData.holoMaps[144]!.pairNumbers[11]! = 1826
    rw [holo_numbers_code144]
    decide
  · exact row_decode_of_list_query directData 1826 (sortPair 37 50) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 37 50) 1 0 1 9 144
      masks037 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[144]!.signs[11]! = (-1)
    rw [holo_signs_code144]
    decide
  · exact Or.inr rfl

theorem holo_row_code144_index012 :
    HoloNaturalRow directData (144 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 144 12 1854 (sortPair 38 49) 1
  · change directData.holoMaps[144]!.pairNumbers[12]! = 1854
    rw [holo_numbers_code144]
    decide
  · exact row_decode_of_list_query directData 1854 (sortPair 38 49) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 38 49) 9 0 9 9 144
      masks038 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[144]!.signs[12]! = 1
    rw [holo_signs_code144]
    decide
  · exact Or.inl rfl

theorem holo_row_code144_index013 :
    HoloNaturalRow directData (144 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 144 13 1881 (sortPair 39 48) 1
  · change directData.holoMaps[144]!.pairNumbers[13]! = 1881
    rw [holo_numbers_code144]
    decide
  · exact row_decode_of_list_query directData 1881 (sortPair 39 48) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 39 48) 9 8 9 1 144
      masks039 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[144]!.signs[13]! = 1
    rw [holo_signs_code144]
    decide
  · exact Or.inl rfl

theorem holo_rows_code144 :
    ∀ i : Fin ((holoCoordinates directData).gram 144).dimension,
      HoloRowSound directData (144 : Fin 256) i := by
  apply holo_rows_of_natural directData 144 14 holo_dimension_code144
  intro j
  fin_cases j
  · exact holo_row_code144_index000
  · exact holo_row_code144_index001
  · exact holo_row_code144_index002
  · exact holo_row_code144_index003
  · exact holo_row_code144_index004
  · exact holo_row_code144_index005
  · exact holo_row_code144_index006
  · exact holo_row_code144_index007
  · exact holo_row_code144_index008
  · exact holo_row_code144_index009
  · exact holo_row_code144_index010
  · exact holo_row_code144_index011
  · exact holo_row_code144_index012
  · exact holo_row_code144_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data
