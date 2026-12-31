/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/HoloCode128/Rows000To019
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code128 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/HoloCode128/Rows000To019.holo_rows_code128
   digest: Exact holo_rows_code128 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes128Data.Code128Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code128_index000 :
    HoloNaturalRow directData (128 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 128 0 3 (sortPair 0 3) 1
  · change directData.holoMaps[128]!.pairNumbers[0]! = 3
    rw [holo_numbers_code128]
    decide
  · exact row_decode_of_list_query directData 3 (sortPair 0 3) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 3) 0 0 0 8 128
      masks000 masks003 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[128]!.signs[0]! = 1
    rw [holo_signs_code128]
    decide
  · exact Or.inl rfl

theorem holo_row_code128_index001 :
    HoloNaturalRow directData (128 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 128 1 265 (sortPair 4 7) 1
  · change directData.holoMaps[128]!.pairNumbers[1]! = 265
    rw [holo_numbers_code128]
    decide
  · exact row_decode_of_list_query directData 265 (sortPair 4 7) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 7) 4 0 4 8 128
      masks004 masks007 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[128]!.signs[1]! = 1
    rw [holo_signs_code128]
    decide
  · exact Or.inl rfl

theorem holo_row_code128_index002 :
    HoloNaturalRow directData (128 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 128 2 511 (sortPair 8 11) 1
  · change directData.holoMaps[128]!.pairNumbers[2]! = 511
    rw [holo_numbers_code128]
    decide
  · exact row_decode_of_list_query directData 511 (sortPair 8 11) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 8 11) 4 4 4 12 128
      masks008 masks011 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[128]!.signs[2]! = 1
    rw [holo_signs_code128]
    decide
  · exact Or.inl rfl

theorem holo_row_code128_index003 :
    HoloNaturalRow directData (128 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 128 3 741 (sortPair 12 15) 1
  · change directData.holoMaps[128]!.pairNumbers[3]! = 741
    rw [holo_numbers_code128]
    decide
  · exact row_decode_of_list_query directData 741 (sortPair 12 15) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 12 15) 0 4 0 12 128
      masks012 masks015 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[128]!.signs[3]! = 1
    rw [holo_signs_code128]
    decide
  · exact Or.inl rfl

theorem holo_row_code128_index004 :
    HoloNaturalRow directData (128 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 128 4 955 (sortPair 16 19) 1
  · change directData.holoMaps[128]!.pairNumbers[4]! = 955
    rw [holo_numbers_code128]
    decide
  · exact row_decode_of_list_query directData 955 (sortPair 16 19) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 16 19) 2 0 2 8 128
      masks016 masks019 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[128]!.signs[4]! = 1
    rw [holo_signs_code128]
    decide
  · exact Or.inl rfl

theorem holo_row_code128_index005 :
    HoloNaturalRow directData (128 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 128 5 1291 (sortPair 23 26) 1
  · change directData.holoMaps[128]!.pairNumbers[5]! = 1291
    rw [holo_numbers_code128]
    decide
  · exact row_decode_of_list_query directData 1291 (sortPair 23 26) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 23 26) 2 2 2 10 128
      masks023 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[128]!.signs[5]! = 1
    rw [holo_signs_code128]
    decide
  · exact Or.inl rfl

theorem holo_row_code128_index006 :
    HoloNaturalRow directData (128 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 128 6 1578 (sortPair 30 33) 1
  · change directData.holoMaps[128]!.pairNumbers[6]! = 1578
    rw [holo_numbers_code128]
    decide
  · exact row_decode_of_list_query directData 1578 (sortPair 30 33) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 30 33) 0 2 0 10 128
      masks030 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[128]!.signs[6]! = 1
    rw [holo_signs_code128]
    decide
  · exact Or.inl rfl

theorem holo_row_code128_index007 :
    HoloNaturalRow directData (128 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 128 7 1816 (sortPair 37 40) 1
  · change directData.holoMaps[128]!.pairNumbers[7]! = 1816
    rw [holo_numbers_code128]
    decide
  · exact row_decode_of_list_query directData 1816 (sortPair 37 40) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 37 40) 1 0 1 8 128
      masks037 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[128]!.signs[7]! = 1
    rw [holo_signs_code128]
    decide
  · exact Or.inl rfl

theorem holo_row_code128_index008 :
    HoloNaturalRow directData (128 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 128 8 2071 (sortPair 47 50) 1
  · change directData.holoMaps[128]!.pairNumbers[8]! = 2071
    rw [holo_numbers_code128]
    decide
  · exact row_decode_of_list_query directData 2071 (sortPair 47 50) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 47 50) 1 1 1 9 128
      masks047 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[128]!.signs[8]! = 1
    rw [holo_signs_code128]
    decide
  · exact Or.inl rfl

theorem holo_row_code128_index009 :
    HoloNaturalRow directData (128 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 128 9 2226 (sortPair 57 60) 1
  · change directData.holoMaps[128]!.pairNumbers[9]! = 2226
    rw [holo_numbers_code128]
    decide
  · exact row_decode_of_list_query directData 2226 (sortPair 57 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 57 60) 0 1 0 9 128
      masks057 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[128]!.signs[9]! = 1
    rw [holo_signs_code128]
    decide
  · exact Or.inl rfl

theorem holo_row_code128_index010 :
    HoloNaturalRow directData (128 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 128 10 68 (sortPair 1 2) (-1)
  · change directData.holoMaps[128]!.pairNumbers[10]! = 68
    rw [holo_numbers_code128]
    decide
  · exact row_decode_of_list_query directData 68 (sortPair 1 2) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 2) 8 0 8 8 128
      masks001 masks002 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[128]!.signs[10]! = (-1)
    rw [holo_signs_code128]
    decide
  · exact Or.inr rfl

theorem holo_row_code128_index011 :
    HoloNaturalRow directData (128 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 128 11 326 (sortPair 5 6) (-1)
  · change directData.holoMaps[128]!.pairNumbers[11]! = 326
    rw [holo_numbers_code128]
    decide
  · exact row_decode_of_list_query directData 326 (sortPair 5 6) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 6) 12 0 12 8 128
      masks005 masks006 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[128]!.signs[11]! = (-1)
    rw [holo_signs_code128]
    decide
  · exact Or.inr rfl

theorem holo_row_code128_index012 :
    HoloNaturalRow directData (128 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 128 12 568 (sortPair 9 10) (-1)
  · change directData.holoMaps[128]!.pairNumbers[12]! = 568
    rw [holo_numbers_code128]
    decide
  · exact row_decode_of_list_query directData 568 (sortPair 9 10) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 9 10) 12 4 12 12 128
      masks009 masks010 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[128]!.signs[12]! = (-1)
    rw [holo_signs_code128]
    decide
  · exact Or.inr rfl

theorem holo_row_code128_index013 :
    HoloNaturalRow directData (128 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 128 13 794 (sortPair 13 14) (-1)
  · change directData.holoMaps[128]!.pairNumbers[13]! = 794
    rw [holo_numbers_code128]
    decide
  · exact row_decode_of_list_query directData 794 (sortPair 13 14) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 13 14) 8 4 8 12 128
      masks013 masks014 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[128]!.signs[13]! = (-1)
    rw [holo_signs_code128]
    decide
  · exact Or.inr rfl

theorem holo_row_code128_index014 :
    HoloNaturalRow directData (128 : Fin 256) 14 := by
  apply holo_natural_row_of_queries directData 128 14 1004 (sortPair 17 18) (-1)
  · change directData.holoMaps[128]!.pairNumbers[14]! = 1004
    rw [holo_numbers_code128]
    decide
  · exact row_decode_of_list_query directData 1004 (sortPair 17 18) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 17 18) 10 0 10 8 128
      masks017 masks018 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[128]!.signs[14]! = (-1)
    rw [holo_signs_code128]
    decide
  · exact Or.inr rfl

theorem holo_row_code128_index015 :
    HoloNaturalRow directData (128 : Fin 256) 15 := by
  apply holo_natural_row_of_queries directData 128 15 1333 (sortPair 24 25) (-1)
  · change directData.holoMaps[128]!.pairNumbers[15]! = 1333
    rw [holo_numbers_code128]
    decide
  · exact row_decode_of_list_query directData 1333 (sortPair 24 25) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 24 25) 10 2 10 10 128
      masks024 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[128]!.signs[15]! = (-1)
    rw [holo_signs_code128]
    decide
  · exact Or.inr rfl

theorem holo_row_code128_index016 :
    HoloNaturalRow directData (128 : Fin 256) 16 := by
  apply holo_natural_row_of_queries directData 128 16 1613 (sortPair 31 32) (-1)
  · change directData.holoMaps[128]!.pairNumbers[16]! = 1613
    rw [holo_numbers_code128]
    decide
  · exact row_decode_of_list_query directData 1613 (sortPair 31 32) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 31 32) 8 2 8 10 128
      masks031 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[128]!.signs[16]! = (-1)
    rw [holo_signs_code128]
    decide
  · exact Or.inr rfl

theorem holo_row_code128_index017 :
    HoloNaturalRow directData (128 : Fin 256) 17 := by
  apply holo_natural_row_of_queries directData 128 17 1844 (sortPair 38 39) (-1)
  · change directData.holoMaps[128]!.pairNumbers[17]! = 1844
    rw [holo_numbers_code128]
    decide
  · exact row_decode_of_list_query directData 1844 (sortPair 38 39) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 38 39) 9 0 9 8 128
      masks038 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[128]!.signs[17]! = (-1)
    rw [holo_signs_code128]
    decide
  · exact Or.inr rfl

theorem holo_row_code128_index018 :
    HoloNaturalRow directData (128 : Fin 256) 18 := by
  apply holo_natural_row_of_queries directData 128 18 2089 (sortPair 48 49) (-1)
  · change directData.holoMaps[128]!.pairNumbers[18]! = 2089
    rw [holo_numbers_code128]
    decide
  · exact row_decode_of_list_query directData 2089 (sortPair 48 49) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 48 49) 9 1 9 9 128
      masks048 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[128]!.signs[18]! = (-1)
    rw [holo_signs_code128]
    decide
  · exact Or.inr rfl

theorem holo_row_code128_index019 :
    HoloNaturalRow directData (128 : Fin 256) 19 := by
  apply holo_natural_row_of_queries directData 128 19 2234 (sortPair 58 59) (-1)
  · change directData.holoMaps[128]!.pairNumbers[19]! = 2234
    rw [holo_numbers_code128]
    decide
  · exact row_decode_of_list_query directData 2234 (sortPair 58 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 58 59) 8 1 8 9 128
      masks058 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[128]!.signs[19]! = (-1)
    rw [holo_signs_code128]
    decide
  · exact Or.inr rfl

theorem holo_rows_code128 :
    ∀ i : Fin ((holoCoordinates directData).gram 128).dimension,
      HoloRowSound directData (128 : Fin 256) i := by
  apply holo_rows_of_natural directData 128 20 holo_dimension_code128
  intro j
  fin_cases j
  · exact holo_row_code128_index000
  · exact holo_row_code128_index001
  · exact holo_row_code128_index002
  · exact holo_row_code128_index003
  · exact holo_row_code128_index004
  · exact holo_row_code128_index005
  · exact holo_row_code128_index006
  · exact holo_row_code128_index007
  · exact holo_row_code128_index008
  · exact holo_row_code128_index009
  · exact holo_row_code128_index010
  · exact holo_row_code128_index011
  · exact holo_row_code128_index012
  · exact holo_row_code128_index013
  · exact holo_row_code128_index014
  · exact holo_row_code128_index015
  · exact holo_row_code128_index016
  · exact holo_row_code128_index017
  · exact holo_row_code128_index018
  · exact holo_row_code128_index019

end PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data
