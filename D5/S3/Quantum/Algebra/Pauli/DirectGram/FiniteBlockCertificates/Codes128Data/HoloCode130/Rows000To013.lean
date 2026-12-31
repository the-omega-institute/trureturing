/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/HoloCode130/Rows000To013
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code130 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/HoloCode130/Rows000To013.holo_rows_code130
   digest: Exact holo_rows_code130 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes128Data.Code130Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code130_index000 :
    HoloNaturalRow directData (130 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 130 0 19 (sortPair 0 19) 1
  · change directData.holoMaps[130]!.pairNumbers[0]! = 19
    rw [holo_numbers_code130]
    decide
  · exact row_decode_of_list_query directData 19 (sortPair 0 19) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 19) 0 0 2 8 130
      masks000 masks019 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[130]!.signs[0]! = 1
    rw [holo_signs_code130]
    decide
  · exact Or.inl rfl

theorem holo_row_code130_index001 :
    HoloNaturalRow directData (130 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 130 1 211 (sortPair 3 16) 1
  · change directData.holoMaps[130]!.pairNumbers[1]! = 211
    rw [holo_numbers_code130]
    decide
  · exact row_decode_of_list_query directData 211 (sortPair 3 16) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 16) 0 8 2 0 130
      masks003 masks016 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[130]!.signs[1]! = 1
    rw [holo_signs_code130]
    decide
  · exact Or.inl rfl

theorem holo_row_code130_index002 :
    HoloNaturalRow directData (130 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 130 2 461 (sortPair 7 20) 1
  · change directData.holoMaps[130]!.pairNumbers[2]! = 461
    rw [holo_numbers_code130]
    decide
  · exact row_decode_of_list_query directData 461 (sortPair 7 20) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 20) 4 8 6 0 130
      masks007 masks020 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[130]!.signs[2]! = 1
    rw [holo_signs_code130]
    decide
  · exact Or.inl rfl

theorem holo_row_code130_index003 :
    HoloNaturalRow directData (130 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 130 3 692 (sortPair 11 21) 1
  · change directData.holoMaps[130]!.pairNumbers[3]! = 692
    rw [holo_numbers_code130]
    decide
  · exact row_decode_of_list_query directData 692 (sortPair 11 21) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 21) 4 12 6 4 130
      masks011 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[130]!.signs[3]! = 1
    rw [holo_signs_code130]
    decide
  · exact Or.inl rfl

theorem holo_row_code130_index004 :
    HoloNaturalRow directData (130 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 130 4 907 (sortPair 15 22) 1
  · change directData.holoMaps[130]!.pairNumbers[4]! = 907
    rw [holo_numbers_code130]
    decide
  · exact row_decode_of_list_query directData 907 (sortPair 15 22) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 22) 0 12 2 4 130
      masks015 masks022 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[130]!.signs[4]! = 1
    rw [holo_signs_code130]
    decide
  · exact Or.inl rfl

theorem holo_row_code130_index005 :
    HoloNaturalRow directData (130 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 130 5 1904 (sortPair 40 44) 1
  · change directData.holoMaps[130]!.pairNumbers[5]! = 1904
    rw [holo_numbers_code130]
    decide
  · exact row_decode_of_list_query directData 1904 (sortPair 40 44) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 40 44) 1 8 3 0 130
      masks040 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[130]!.signs[5]! = 1
    rw [holo_signs_code130]
    decide
  · exact Or.inl rfl

theorem holo_row_code130_index006 :
    HoloNaturalRow directData (130 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 130 6 2129 (sortPair 50 54) 1
  · change directData.holoMaps[130]!.pairNumbers[6]! = 2129
    rw [holo_numbers_code130]
    decide
  · exact row_decode_of_list_query directData 2129 (sortPair 50 54) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 50 54) 1 9 3 1 130
      masks050 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[130]!.signs[6]! = 1
    rw [holo_signs_code130]
    decide
  · exact Or.inl rfl

theorem holo_row_code130_index007 :
    HoloNaturalRow directData (130 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 130 7 2254 (sortPair 60 64) 1
  · change directData.holoMaps[130]!.pairNumbers[7]! = 2254
    rw [holo_numbers_code130]
    decide
  · exact row_decode_of_list_query directData 2254 (sortPair 60 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 60 64) 0 9 2 1 130
      masks060 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[130]!.signs[7]! = 1
    rw [holo_signs_code130]
    decide
  · exact Or.inl rfl

theorem holo_row_code130_index008 :
    HoloNaturalRow directData (130 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 130 8 148 (sortPair 2 17) (-1)
  · change directData.holoMaps[130]!.pairNumbers[8]! = 148
    rw [holo_numbers_code130]
    decide
  · exact row_decode_of_list_query directData 148 (sortPair 2 17) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 17) 8 8 10 0 130
      masks002 masks017 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[130]!.signs[8]! = (-1)
    rw [holo_signs_code130]
    decide
  · exact Or.inr rfl

theorem holo_row_code130_index009 :
    HoloNaturalRow directData (130 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 130 9 84 (sortPair 1 18) (-1)
  · change directData.holoMaps[130]!.pairNumbers[9]! = 84
    rw [holo_numbers_code130]
    decide
  · exact row_decode_of_list_query directData 84 (sortPair 1 18) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 18) 8 0 10 8 130
      masks001 masks018 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[130]!.signs[9]! = (-1)
    rw [holo_signs_code130]
    decide
  · exact Or.inr rfl

theorem holo_row_code130_index010 :
    HoloNaturalRow directData (130 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 130 10 1298 (sortPair 23 33) 1
  · change directData.holoMaps[130]!.pairNumbers[10]! = 1298
    rw [holo_numbers_code130]
    decide
  · exact row_decode_of_list_query directData 1298 (sortPair 23 33) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 23 33) 2 2 0 10 130
      masks023 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[130]!.signs[10]! = 1
    rw [holo_signs_code130]
    decide
  · exact Or.inl rfl

theorem holo_row_code130_index011 :
    HoloNaturalRow directData (130 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 130 11 1421 (sortPair 26 30) 1
  · change directData.holoMaps[130]!.pairNumbers[11]! = 1421
    rw [holo_numbers_code130]
    decide
  · exact row_decode_of_list_query directData 1421 (sortPair 26 30) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 26 30) 2 10 0 2 130
      masks026 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[130]!.signs[11]! = 1
    rw [holo_signs_code130]
    decide
  · exact Or.inl rfl

theorem holo_row_code130_index012 :
    HoloNaturalRow directData (130 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 130 12 1381 (sortPair 25 31) (-1)
  · change directData.holoMaps[130]!.pairNumbers[12]! = 1381
    rw [holo_numbers_code130]
    decide
  · exact row_decode_of_list_query directData 1381 (sortPair 25 31) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 25 31) 10 10 8 2 130
      masks025 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[130]!.signs[12]! = (-1)
    rw [holo_signs_code130]
    decide
  · exact Or.inr rfl

theorem holo_row_code130_index013 :
    HoloNaturalRow directData (130 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 130 13 1340 (sortPair 24 32) (-1)
  · change directData.holoMaps[130]!.pairNumbers[13]! = 1340
    rw [holo_numbers_code130]
    decide
  · exact row_decode_of_list_query directData 1340 (sortPair 24 32) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 24 32) 10 2 8 10 130
      masks024 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[130]!.signs[13]! = (-1)
    rw [holo_signs_code130]
    decide
  · exact Or.inr rfl

theorem holo_rows_code130 :
    ∀ i : Fin ((holoCoordinates directData).gram 130).dimension,
      HoloRowSound directData (130 : Fin 256) i := by
  apply holo_rows_of_natural directData 130 14 holo_dimension_code130
  intro j
  fin_cases j
  · exact holo_row_code130_index000
  · exact holo_row_code130_index001
  · exact holo_row_code130_index002
  · exact holo_row_code130_index003
  · exact holo_row_code130_index004
  · exact holo_row_code130_index005
  · exact holo_row_code130_index006
  · exact holo_row_code130_index007
  · exact holo_row_code130_index008
  · exact holo_row_code130_index009
  · exact holo_row_code130_index010
  · exact holo_row_code130_index011
  · exact holo_row_code130_index012
  · exact holo_row_code130_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data
