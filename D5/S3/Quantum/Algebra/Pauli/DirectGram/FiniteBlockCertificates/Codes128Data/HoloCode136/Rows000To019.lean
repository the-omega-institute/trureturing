/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/HoloCode136/Rows000To019
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code136 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/HoloCode136/Rows000To019.holo_rows_code136
   digest: Exact holo_rows_code136 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes128Data.Code136Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code136_index000 :
    HoloNaturalRow directData (136 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 136 0 2 (sortPair 0 2) 1
  · change directData.holoMaps[136]!.pairNumbers[0]! = 2
    rw [holo_numbers_code136]
    decide
  · exact row_decode_of_list_query directData 2 (sortPair 0 2) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 2) 0 0 8 8 136
      masks000 masks002 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[136]!.signs[0]! = 1
    rw [holo_signs_code136]
    decide
  · exact Or.inl rfl

theorem holo_row_code136_index001 :
    HoloNaturalRow directData (136 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 136 1 264 (sortPair 4 6) 1
  · change directData.holoMaps[136]!.pairNumbers[1]! = 264
    rw [holo_numbers_code136]
    decide
  · exact row_decode_of_list_query directData 264 (sortPair 4 6) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 6) 4 0 12 8 136
      masks004 masks006 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[136]!.signs[1]! = 1
    rw [holo_signs_code136]
    decide
  · exact Or.inl rfl

theorem holo_row_code136_index002 :
    HoloNaturalRow directData (136 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 136 2 510 (sortPair 8 10) 1
  · change directData.holoMaps[136]!.pairNumbers[2]! = 510
    rw [holo_numbers_code136]
    decide
  · exact row_decode_of_list_query directData 510 (sortPair 8 10) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 8 10) 4 4 12 12 136
      masks008 masks010 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[136]!.signs[2]! = 1
    rw [holo_signs_code136]
    decide
  · exact Or.inl rfl

theorem holo_row_code136_index003 :
    HoloNaturalRow directData (136 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 136 3 740 (sortPair 12 14) 1
  · change directData.holoMaps[136]!.pairNumbers[3]! = 740
    rw [holo_numbers_code136]
    decide
  · exact row_decode_of_list_query directData 740 (sortPair 12 14) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 12 14) 0 4 8 12 136
      masks012 masks014 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[136]!.signs[3]! = 1
    rw [holo_signs_code136]
    decide
  · exact Or.inl rfl

theorem holo_row_code136_index004 :
    HoloNaturalRow directData (136 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 136 4 954 (sortPair 16 18) 1
  · change directData.holoMaps[136]!.pairNumbers[4]! = 954
    rw [holo_numbers_code136]
    decide
  · exact row_decode_of_list_query directData 954 (sortPair 16 18) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 16 18) 2 0 10 8 136
      masks016 masks018 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[136]!.signs[4]! = 1
    rw [holo_signs_code136]
    decide
  · exact Or.inl rfl

theorem holo_row_code136_index005 :
    HoloNaturalRow directData (136 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 136 5 1290 (sortPair 23 25) 1
  · change directData.holoMaps[136]!.pairNumbers[5]! = 1290
    rw [holo_numbers_code136]
    decide
  · exact row_decode_of_list_query directData 1290 (sortPair 23 25) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 23 25) 2 2 10 10 136
      masks023 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[136]!.signs[5]! = 1
    rw [holo_signs_code136]
    decide
  · exact Or.inl rfl

theorem holo_row_code136_index006 :
    HoloNaturalRow directData (136 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 136 6 1577 (sortPair 30 32) 1
  · change directData.holoMaps[136]!.pairNumbers[6]! = 1577
    rw [holo_numbers_code136]
    decide
  · exact row_decode_of_list_query directData 1577 (sortPair 30 32) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 30 32) 0 2 8 10 136
      masks030 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[136]!.signs[6]! = 1
    rw [holo_signs_code136]
    decide
  · exact Or.inl rfl

theorem holo_row_code136_index007 :
    HoloNaturalRow directData (136 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 136 7 1815 (sortPair 37 39) 1
  · change directData.holoMaps[136]!.pairNumbers[7]! = 1815
    rw [holo_numbers_code136]
    decide
  · exact row_decode_of_list_query directData 1815 (sortPair 37 39) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 37 39) 1 0 9 8 136
      masks037 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[136]!.signs[7]! = 1
    rw [holo_signs_code136]
    decide
  · exact Or.inl rfl

theorem holo_row_code136_index008 :
    HoloNaturalRow directData (136 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 136 8 2070 (sortPair 47 49) 1
  · change directData.holoMaps[136]!.pairNumbers[8]! = 2070
    rw [holo_numbers_code136]
    decide
  · exact row_decode_of_list_query directData 2070 (sortPair 47 49) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 47 49) 1 1 9 9 136
      masks047 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[136]!.signs[8]! = 1
    rw [holo_signs_code136]
    decide
  · exact Or.inl rfl

theorem holo_row_code136_index009 :
    HoloNaturalRow directData (136 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 136 9 2225 (sortPair 57 59) 1
  · change directData.holoMaps[136]!.pairNumbers[9]! = 2225
    rw [holo_numbers_code136]
    decide
  · exact row_decode_of_list_query directData 2225 (sortPair 57 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 57 59) 0 1 8 9 136
      masks057 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[136]!.signs[9]! = 1
    rw [holo_signs_code136]
    decide
  · exact Or.inl rfl

theorem holo_row_code136_index010 :
    HoloNaturalRow directData (136 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 136 10 69 (sortPair 1 3) (-1)
  · change directData.holoMaps[136]!.pairNumbers[10]! = 69
    rw [holo_numbers_code136]
    decide
  · exact row_decode_of_list_query directData 69 (sortPair 1 3) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 3) 8 0 0 8 136
      masks001 masks003 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[136]!.signs[10]! = (-1)
    rw [holo_signs_code136]
    decide
  · exact Or.inr rfl

theorem holo_row_code136_index011 :
    HoloNaturalRow directData (136 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 136 11 327 (sortPair 5 7) (-1)
  · change directData.holoMaps[136]!.pairNumbers[11]! = 327
    rw [holo_numbers_code136]
    decide
  · exact row_decode_of_list_query directData 327 (sortPair 5 7) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 7) 12 0 4 8 136
      masks005 masks007 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[136]!.signs[11]! = (-1)
    rw [holo_signs_code136]
    decide
  · exact Or.inr rfl

theorem holo_row_code136_index012 :
    HoloNaturalRow directData (136 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 136 12 569 (sortPair 9 11) (-1)
  · change directData.holoMaps[136]!.pairNumbers[12]! = 569
    rw [holo_numbers_code136]
    decide
  · exact row_decode_of_list_query directData 569 (sortPair 9 11) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 9 11) 12 4 4 12 136
      masks009 masks011 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[136]!.signs[12]! = (-1)
    rw [holo_signs_code136]
    decide
  · exact Or.inr rfl

theorem holo_row_code136_index013 :
    HoloNaturalRow directData (136 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 136 13 795 (sortPair 13 15) (-1)
  · change directData.holoMaps[136]!.pairNumbers[13]! = 795
    rw [holo_numbers_code136]
    decide
  · exact row_decode_of_list_query directData 795 (sortPair 13 15) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 13 15) 8 4 0 12 136
      masks013 masks015 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[136]!.signs[13]! = (-1)
    rw [holo_signs_code136]
    decide
  · exact Or.inr rfl

theorem holo_row_code136_index014 :
    HoloNaturalRow directData (136 : Fin 256) 14 := by
  apply holo_natural_row_of_queries directData 136 14 1005 (sortPair 17 19) (-1)
  · change directData.holoMaps[136]!.pairNumbers[14]! = 1005
    rw [holo_numbers_code136]
    decide
  · exact row_decode_of_list_query directData 1005 (sortPair 17 19) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 17 19) 10 0 2 8 136
      masks017 masks019 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[136]!.signs[14]! = (-1)
    rw [holo_signs_code136]
    decide
  · exact Or.inr rfl

theorem holo_row_code136_index015 :
    HoloNaturalRow directData (136 : Fin 256) 15 := by
  apply holo_natural_row_of_queries directData 136 15 1334 (sortPair 24 26) (-1)
  · change directData.holoMaps[136]!.pairNumbers[15]! = 1334
    rw [holo_numbers_code136]
    decide
  · exact row_decode_of_list_query directData 1334 (sortPair 24 26) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 24 26) 10 2 2 10 136
      masks024 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[136]!.signs[15]! = (-1)
    rw [holo_signs_code136]
    decide
  · exact Or.inr rfl

theorem holo_row_code136_index016 :
    HoloNaturalRow directData (136 : Fin 256) 16 := by
  apply holo_natural_row_of_queries directData 136 16 1614 (sortPair 31 33) (-1)
  · change directData.holoMaps[136]!.pairNumbers[16]! = 1614
    rw [holo_numbers_code136]
    decide
  · exact row_decode_of_list_query directData 1614 (sortPair 31 33) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 31 33) 8 2 0 10 136
      masks031 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[136]!.signs[16]! = (-1)
    rw [holo_signs_code136]
    decide
  · exact Or.inr rfl

theorem holo_row_code136_index017 :
    HoloNaturalRow directData (136 : Fin 256) 17 := by
  apply holo_natural_row_of_queries directData 136 17 1845 (sortPair 38 40) (-1)
  · change directData.holoMaps[136]!.pairNumbers[17]! = 1845
    rw [holo_numbers_code136]
    decide
  · exact row_decode_of_list_query directData 1845 (sortPair 38 40) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 38 40) 9 0 1 8 136
      masks038 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[136]!.signs[17]! = (-1)
    rw [holo_signs_code136]
    decide
  · exact Or.inr rfl

theorem holo_row_code136_index018 :
    HoloNaturalRow directData (136 : Fin 256) 18 := by
  apply holo_natural_row_of_queries directData 136 18 2090 (sortPair 48 50) (-1)
  · change directData.holoMaps[136]!.pairNumbers[18]! = 2090
    rw [holo_numbers_code136]
    decide
  · exact row_decode_of_list_query directData 2090 (sortPair 48 50) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 48 50) 9 1 1 9 136
      masks048 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[136]!.signs[18]! = (-1)
    rw [holo_signs_code136]
    decide
  · exact Or.inr rfl

theorem holo_row_code136_index019 :
    HoloNaturalRow directData (136 : Fin 256) 19 := by
  apply holo_natural_row_of_queries directData 136 19 2235 (sortPair 58 60) (-1)
  · change directData.holoMaps[136]!.pairNumbers[19]! = 2235
    rw [holo_numbers_code136]
    decide
  · exact row_decode_of_list_query directData 2235 (sortPair 58 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 58 60) 8 1 0 9 136
      masks058 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[136]!.signs[19]! = (-1)
    rw [holo_signs_code136]
    decide
  · exact Or.inr rfl

theorem holo_rows_code136 :
    ∀ i : Fin ((holoCoordinates directData).gram 136).dimension,
      HoloRowSound directData (136 : Fin 256) i := by
  apply holo_rows_of_natural directData 136 20 holo_dimension_code136
  intro j
  fin_cases j
  · exact holo_row_code136_index000
  · exact holo_row_code136_index001
  · exact holo_row_code136_index002
  · exact holo_row_code136_index003
  · exact holo_row_code136_index004
  · exact holo_row_code136_index005
  · exact holo_row_code136_index006
  · exact holo_row_code136_index007
  · exact holo_row_code136_index008
  · exact holo_row_code136_index009
  · exact holo_row_code136_index010
  · exact holo_row_code136_index011
  · exact holo_row_code136_index012
  · exact holo_row_code136_index013
  · exact holo_row_code136_index014
  · exact holo_row_code136_index015
  · exact holo_row_code136_index016
  · exact holo_row_code136_index017
  · exact holo_row_code136_index018
  · exact holo_row_code136_index019

end PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data
