/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/HoloCode206/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code206 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/HoloCode206/Rows000To008.holo_rows_code206
   digest: Exact holo_rows_code206 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes192Data.Code206Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code206_index000 :
    HoloNaturalRow directData (206 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 206 0 152 (sortPair 2 21) 1
  · change directData.holoMaps[206]!.pairNumbers[0]! = 152
    rw [holo_numbers_code206]
    decide
  · exact row_decode_of_list_query directData 152 (sortPair 2 21) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 21) 8 8 6 4 206
      masks002 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[206]!.signs[0]! = 1
    rw [holo_signs_code206]
    decide
  · exact Or.inl rfl

theorem holo_row_code206_index001 :
    HoloNaturalRow directData (206 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 206 1 518 (sortPair 8 18) 1
  · change directData.holoMaps[206]!.pairNumbers[1]! = 518
    rw [holo_numbers_code206]
    decide
  · exact row_decode_of_list_query directData 518 (sortPair 8 18) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 8 18) 4 4 10 8 206
      masks008 masks018 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[206]!.signs[1]! = 1
    rw [holo_signs_code206]
    decide
  · exact Or.inl rfl

theorem holo_row_code206_index002 :
    HoloNaturalRow directData (206 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 206 2 631 (sortPair 10 16) 1
  · change directData.holoMaps[206]!.pairNumbers[2]! = 631
    rw [holo_numbers_code206]
    decide
  · exact row_decode_of_list_query directData 631 (sortPair 10 16) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 16) 12 12 2 0 206
      masks010 masks016 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[206]!.signs[2]! = 1
    rw [holo_signs_code206]
    decide
  · exact Or.inl rfl

theorem holo_row_code206_index003 :
    HoloNaturalRow directData (206 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 206 3 577 (sortPair 9 19) (-1)
  · change directData.holoMaps[206]!.pairNumbers[3]! = 577
    rw [holo_numbers_code206]
    decide
  · exact row_decode_of_list_query directData 577 (sortPair 9 19) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 9 19) 12 4 2 8 206
      masks009 masks019 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[206]!.signs[3]! = (-1)
    rw [holo_signs_code206]
    decide
  · exact Or.inr rfl

theorem holo_row_code206_index004 :
    HoloNaturalRow directData (206 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 206 4 688 (sortPair 11 17) (-1)
  · change directData.holoMaps[206]!.pairNumbers[4]! = 688
    rw [holo_numbers_code206]
    decide
  · exact row_decode_of_list_query directData 688 (sortPair 11 17) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 17) 4 12 10 0 206
      masks011 masks017 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[206]!.signs[4]! = (-1)
    rw [holo_signs_code206]
    decide
  · exact Or.inr rfl

theorem holo_row_code206_index005 :
    HoloNaturalRow directData (206 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 206 5 403 (sortPair 6 22) (-1)
  · change directData.holoMaps[206]!.pairNumbers[5]! = 403
    rw [holo_numbers_code206]
    decide
  · exact row_decode_of_list_query directData 403 (sortPair 6 22) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 22) 12 8 2 4 206
      masks006 masks022 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[206]!.signs[5]! = (-1)
    rw [holo_signs_code206]
    decide
  · exact Or.inr rfl

theorem holo_row_code206_index006 :
    HoloNaturalRow directData (206 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 206 6 853 (sortPair 14 20) (-1)
  · change directData.holoMaps[206]!.pairNumbers[6]! = 853
    rw [holo_numbers_code206]
    decide
  · exact row_decode_of_list_query directData 853 (sortPair 14 20) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 20) 8 12 6 0 206
      masks014 masks020 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[206]!.signs[6]! = (-1)
    rw [holo_signs_code206]
    decide
  · exact Or.inr rfl

theorem holo_row_code206_index007 :
    HoloNaturalRow directData (206 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 206 7 1385 (sortPair 25 35) 1
  · change directData.holoMaps[206]!.pairNumbers[7]! = 1385
    rw [holo_numbers_code206]
    decide
  · exact row_decode_of_list_query directData 1385 (sortPair 25 35) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 25 35) 10 10 4 6 206
      masks025 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[206]!.signs[7]! = 1
    rw [holo_signs_code206]
    decide
  · exact Or.inl rfl

theorem holo_row_code206_index008 :
    HoloNaturalRow directData (206 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 206 8 1502 (sortPair 28 32) 1
  · change directData.holoMaps[206]!.pairNumbers[8]! = 1502
    rw [holo_numbers_code206]
    decide
  · exact row_decode_of_list_query directData 1502 (sortPair 28 32) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 28 32) 6 6 8 10 206
      masks028 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[206]!.signs[8]! = 1
    rw [holo_signs_code206]
    decide
  · exact Or.inl rfl

theorem holo_rows_code206 :
    ∀ i : Fin ((holoCoordinates directData).gram 206).dimension,
      HoloRowSound directData (206 : Fin 256) i := by
  apply holo_rows_of_natural directData 206 9 holo_dimension_code206
  intro j
  fin_cases j
  · exact holo_row_code206_index000
  · exact holo_row_code206_index001
  · exact holo_row_code206_index002
  · exact holo_row_code206_index003
  · exact holo_row_code206_index004
  · exact holo_row_code206_index005
  · exact holo_row_code206_index006
  · exact holo_row_code206_index007
  · exact holo_row_code206_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data
