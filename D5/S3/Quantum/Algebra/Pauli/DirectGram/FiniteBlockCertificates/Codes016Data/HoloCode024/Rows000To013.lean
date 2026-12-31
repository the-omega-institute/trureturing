/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/HoloCode024/Rows000To013
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code024 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/HoloCode024/Rows000To013.holo_rows_code024
   digest: Exact holo_rows_code024 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes016Data.Code024Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code024_index000 :
    HoloNaturalRow directData (24 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 24 0 58 (sortPair 0 58) 1
  · change directData.holoMaps[24]!.pairNumbers[0]! = 58
    rw [holo_numbers_code024]
    decide
  · exact row_decode_of_list_query directData 58 (sortPair 0 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 58) 0 0 8 1 24
      masks000 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[24]!.signs[0]! = 1
    rw [holo_signs_code024]
    decide
  · exact Or.inl rfl

theorem holo_row_code024_index001 :
    HoloNaturalRow directData (24 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 24 1 123 (sortPair 1 57) 1
  · change directData.holoMaps[24]!.pairNumbers[1]! = 123
    rw [holo_numbers_code024]
    decide
  · exact row_decode_of_list_query directData 123 (sortPair 1 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 57) 8 0 0 1 24
      masks001 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[24]!.signs[1]! = 1
    rw [holo_signs_code024]
    decide
  · exact Or.inl rfl

theorem holo_row_code024_index002 :
    HoloNaturalRow directData (24 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 24 2 381 (sortPair 5 61) 1
  · change directData.holoMaps[24]!.pairNumbers[2]! = 381
    rw [holo_numbers_code024]
    decide
  · exact row_decode_of_list_query directData 381 (sortPair 5 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 61) 12 0 4 1 24
      masks005 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[24]!.signs[2]! = 1
    rw [holo_signs_code024]
    decide
  · exact Or.inl rfl

theorem holo_row_code024_index003 :
    HoloNaturalRow directData (24 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 24 3 620 (sortPair 9 62) 1
  · change directData.holoMaps[24]!.pairNumbers[3]! = 620
    rw [holo_numbers_code024]
    decide
  · exact row_decode_of_list_query directData 620 (sortPair 9 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 9 62) 12 4 4 5 24
      masks009 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[24]!.signs[3]! = 1
    rw [holo_signs_code024]
    decide
  · exact Or.inl rfl

theorem holo_row_code024_index004 :
    HoloNaturalRow directData (24 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 24 4 843 (sortPair 13 63) 1
  · change directData.holoMaps[24]!.pairNumbers[4]! = 843
    rw [holo_numbers_code024]
    decide
  · exact row_decode_of_list_query directData 843 (sortPair 13 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 13 63) 8 4 0 5 24
      masks013 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[24]!.signs[4]! = 1
    rw [holo_signs_code024]
    decide
  · exact Or.inl rfl

theorem holo_row_code024_index005 :
    HoloNaturalRow directData (24 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 24 5 1050 (sortPair 17 64) 1
  · change directData.holoMaps[24]!.pairNumbers[5]! = 1050
    rw [holo_numbers_code024]
    decide
  · exact row_decode_of_list_query directData 1050 (sortPair 17 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 17 64) 10 0 2 1 24
      masks017 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[24]!.signs[5]! = 1
    rw [holo_signs_code024]
    decide
  · exact Or.inl rfl

theorem holo_row_code024_index006 :
    HoloNaturalRow directData (24 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 24 6 1373 (sortPair 24 65) 1
  · change directData.holoMaps[24]!.pairNumbers[6]! = 1373
    rw [holo_numbers_code024]
    decide
  · exact row_decode_of_list_query directData 1373 (sortPair 24 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 24 65) 10 2 2 3 24
      masks024 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[24]!.signs[6]! = 1
    rw [holo_signs_code024]
    decide
  · exact Or.inl rfl

theorem holo_row_code024_index007 :
    HoloNaturalRow directData (24 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 24 7 1647 (sortPair 31 66) 1
  · change directData.holoMaps[24]!.pairNumbers[7]! = 1647
    rw [holo_numbers_code024]
    decide
  · exact row_decode_of_list_query directData 1647 (sortPair 31 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 31 66) 8 2 0 3 24
      masks031 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[24]!.signs[7]! = 1
    rw [holo_signs_code024]
    decide
  · exact Or.inl rfl

theorem holo_row_code024_index008 :
    HoloNaturalRow directData (24 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 24 8 191 (sortPair 2 60) 1
  · change directData.holoMaps[24]!.pairNumbers[8]! = 191
    rw [holo_numbers_code024]
    decide
  · exact row_decode_of_list_query directData 191 (sortPair 2 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 60) 8 8 0 9 24
      masks002 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[24]!.signs[8]! = 1
    rw [holo_signs_code024]
    decide
  · exact Or.inl rfl

theorem holo_row_code024_index009 :
    HoloNaturalRow directData (24 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 24 9 254 (sortPair 3 59) 1
  · change directData.holoMaps[24]!.pairNumbers[9]! = 254
    rw [holo_numbers_code024]
    decide
  · exact row_decode_of_list_query directData 254 (sortPair 3 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 59) 0 8 8 9 24
      masks003 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[24]!.signs[9]! = 1
    rw [holo_signs_code024]
    decide
  · exact Or.inl rfl

theorem holo_row_code024_index010 :
    HoloNaturalRow directData (24 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 24 10 1852 (sortPair 38 47) (-1)
  · change directData.holoMaps[24]!.pairNumbers[10]! = 1852
    rw [holo_numbers_code024]
    decide
  · exact row_decode_of_list_query directData 1852 (sortPair 38 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 38 47) 9 0 1 1 24
      masks038 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[24]!.signs[10]! = (-1)
    rw [holo_signs_code024]
    decide
  · exact Or.inr rfl

theorem holo_row_code024_index011 :
    HoloNaturalRow directData (24 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 24 11 1824 (sortPair 37 48) (-1)
  · change directData.holoMaps[24]!.pairNumbers[11]! = 1824
    rw [holo_numbers_code024]
    decide
  · exact row_decode_of_list_query directData 1824 (sortPair 37 48) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 37 48) 1 0 9 1 24
      masks037 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[24]!.signs[11]! = (-1)
    rw [holo_signs_code024]
    decide
  · exact Or.inr rfl

theorem holo_row_code024_index012 :
    HoloNaturalRow directData (24 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 24 12 1909 (sortPair 40 49) (-1)
  · change directData.holoMaps[24]!.pairNumbers[12]! = 1909
    rw [holo_numbers_code024]
    decide
  · exact row_decode_of_list_query directData 1909 (sortPair 40 49) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 40 49) 1 8 9 9 24
      masks040 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[24]!.signs[12]! = (-1)
    rw [holo_signs_code024]
    decide
  · exact Or.inr rfl

theorem holo_row_code024_index013 :
    HoloNaturalRow directData (24 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 24 13 1883 (sortPair 39 50) (-1)
  · change directData.holoMaps[24]!.pairNumbers[13]! = 1883
    rw [holo_numbers_code024]
    decide
  · exact row_decode_of_list_query directData 1883 (sortPair 39 50) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 39 50) 9 8 1 9 24
      masks039 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[24]!.signs[13]! = (-1)
    rw [holo_signs_code024]
    decide
  · exact Or.inr rfl

theorem holo_rows_code024 :
    ∀ i : Fin ((holoCoordinates directData).gram 24).dimension,
      HoloRowSound directData (24 : Fin 256) i := by
  apply holo_rows_of_natural directData 24 14 holo_dimension_code024
  intro j
  fin_cases j
  · exact holo_row_code024_index000
  · exact holo_row_code024_index001
  · exact holo_row_code024_index002
  · exact holo_row_code024_index003
  · exact holo_row_code024_index004
  · exact holo_row_code024_index005
  · exact holo_row_code024_index006
  · exact holo_row_code024_index007
  · exact holo_row_code024_index008
  · exact holo_row_code024_index009
  · exact holo_row_code024_index010
  · exact holo_row_code024_index011
  · exact holo_row_code024_index012
  · exact holo_row_code024_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data
