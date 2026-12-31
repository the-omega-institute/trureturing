/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/HoloCode193/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code193 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/HoloCode193/Rows000To008.holo_rows_code193
   digest: Exact holo_rows_code193 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes192Data.Code193Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code193_index000 :
    HoloNaturalRow directData (193 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 193 0 238 (sortPair 3 43) 1
  · change directData.holoMaps[193]!.pairNumbers[0]! = 238
    rw [holo_numbers_code193]
    decide
  · exact row_decode_of_list_query directData 238 (sortPair 3 43) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 43) 0 8 1 4 193
      masks003 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[193]!.signs[0]! = 1
    rw [holo_signs_code193]
    decide
  · exact Or.inl rfl

theorem holo_row_code193_index001 :
    HoloNaturalRow directData (193 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 193 1 766 (sortPair 12 40) 1
  · change directData.holoMaps[193]!.pairNumbers[1]! = 766
    rw [holo_numbers_code193]
    decide
  · exact row_decode_of_list_query directData 766 (sortPair 12 40) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 12 40) 0 4 1 8 193
      masks012 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[193]!.signs[1]! = 1
    rw [holo_signs_code193]
    decide
  · exact Or.inl rfl

theorem holo_row_code193_index002 :
    HoloNaturalRow directData (193 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 193 2 922 (sortPair 15 37) 1
  · change directData.holoMaps[193]!.pairNumbers[2]! = 922
    rw [holo_numbers_code193]
    decide
  · exact row_decode_of_list_query directData 922 (sortPair 15 37) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 37) 0 12 1 0 193
      masks015 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[193]!.signs[2]! = 1
    rw [holo_signs_code193]
    decide
  · exact Or.inl rfl

theorem holo_row_code193_index003 :
    HoloNaturalRow directData (193 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 193 3 871 (sortPair 14 38) (-1)
  · change directData.holoMaps[193]!.pairNumbers[3]! = 871
    rw [holo_numbers_code193]
    decide
  · exact row_decode_of_list_query directData 871 (sortPair 14 38) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 38) 8 12 9 0 193
      masks014 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[193]!.signs[3]! = (-1)
    rw [holo_signs_code193]
    decide
  · exact Or.inr rfl

theorem holo_row_code193_index004 :
    HoloNaturalRow directData (193 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 193 4 819 (sortPair 13 39) (-1)
  · change directData.holoMaps[193]!.pairNumbers[4]! = 819
    rw [holo_numbers_code193]
    decide
  · exact row_decode_of_list_query directData 819 (sortPair 13 39) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 13 39) 8 4 9 8 193
      masks013 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[193]!.signs[4]! = (-1)
    rw [holo_signs_code193]
    decide
  · exact Or.inr rfl

theorem holo_row_code193_index005 :
    HoloNaturalRow directData (193 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 193 5 712 (sortPair 11 41) (-1)
  · change directData.holoMaps[193]!.pairNumbers[5]! = 712
    rw [holo_numbers_code193]
    decide
  · exact row_decode_of_list_query directData 712 (sortPair 11 41) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 41) 4 12 5 0 193
      masks011 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[193]!.signs[5]! = (-1)
    rw [holo_signs_code193]
    decide
  · exact Or.inr rfl

theorem holo_row_code193_index006 :
    HoloNaturalRow directData (193 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 193 6 483 (sortPair 7 42) (-1)
  · change directData.holoMaps[193]!.pairNumbers[6]! = 483
    rw [holo_numbers_code193]
    decide
  · exact row_decode_of_list_query directData 483 (sortPair 7 42) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 42) 4 8 5 4 193
      masks007 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[193]!.signs[6]! = (-1)
    rw [holo_signs_code193]
    decide
  · exact Or.inr rfl

theorem holo_row_code193_index007 :
    HoloNaturalRow directData (193 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 193 7 2138 (sortPair 50 63) 1
  · change directData.holoMaps[193]!.pairNumbers[7]! = 2138
    rw [holo_numbers_code193]
    decide
  · exact row_decode_of_list_query directData 2138 (sortPair 50 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 50 63) 1 9 0 5 193
      masks050 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[193]!.signs[7]! = 1
    rw [holo_signs_code193]
    decide
  · exact Or.inl rfl

theorem holo_row_code193_index008 :
    HoloNaturalRow directData (193 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 193 8 2180 (sortPair 53 60) 1
  · change directData.holoMaps[193]!.pairNumbers[8]! = 2180
    rw [holo_numbers_code193]
    decide
  · exact row_decode_of_list_query directData 2180 (sortPair 53 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 53 60) 1 5 0 9 193
      masks053 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[193]!.signs[8]! = 1
    rw [holo_signs_code193]
    decide
  · exact Or.inl rfl

theorem holo_rows_code193 :
    ∀ i : Fin ((holoCoordinates directData).gram 193).dimension,
      HoloRowSound directData (193 : Fin 256) i := by
  apply holo_rows_of_natural directData 193 9 holo_dimension_code193
  intro j
  fin_cases j
  · exact holo_row_code193_index000
  · exact holo_row_code193_index001
  · exact holo_row_code193_index002
  · exact holo_row_code193_index003
  · exact holo_row_code193_index004
  · exact holo_row_code193_index005
  · exact holo_row_code193_index006
  · exact holo_row_code193_index007
  · exact holo_row_code193_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data
