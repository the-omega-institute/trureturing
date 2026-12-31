/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/HoloCode201/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code201 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/HoloCode201/Rows000To008.holo_rows_code201
   digest: Exact holo_rows_code201 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes192Data.Code201Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code201_index000 :
    HoloNaturalRow directData (201 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 201 0 174 (sortPair 2 43) 1
  · change directData.holoMaps[201]!.pairNumbers[0]! = 174
    rw [holo_numbers_code201]
    decide
  · exact row_decode_of_list_query directData 174 (sortPair 2 43) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 43) 8 8 1 4 201
      masks002 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[201]!.signs[0]! = 1
    rw [holo_signs_code201]
    decide
  · exact Or.inl rfl

theorem holo_row_code201_index001 :
    HoloNaturalRow directData (201 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 201 1 765 (sortPair 12 39) 1
  · change directData.holoMaps[201]!.pairNumbers[1]! = 765
    rw [holo_numbers_code201]
    decide
  · exact row_decode_of_list_query directData 765 (sortPair 12 39) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 12 39) 0 4 9 8 201
      masks012 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[201]!.signs[1]! = 1
    rw [holo_signs_code201]
    decide
  · exact Or.inl rfl

theorem holo_row_code201_index002 :
    HoloNaturalRow directData (201 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 201 2 870 (sortPair 14 37) 1
  · change directData.holoMaps[201]!.pairNumbers[2]! = 870
    rw [holo_numbers_code201]
    decide
  · exact row_decode_of_list_query directData 870 (sortPair 14 37) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 37) 8 12 1 0 201
      masks014 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[201]!.signs[2]! = 1
    rw [holo_signs_code201]
    decide
  · exact Or.inl rfl

theorem holo_row_code201_index003 :
    HoloNaturalRow directData (201 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 201 3 820 (sortPair 13 40) (-1)
  · change directData.holoMaps[201]!.pairNumbers[3]! = 820
    rw [holo_numbers_code201]
    decide
  · exact row_decode_of_list_query directData 820 (sortPair 13 40) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 13 40) 8 4 1 8 201
      masks013 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[201]!.signs[3]! = (-1)
    rw [holo_signs_code201]
    decide
  · exact Or.inr rfl

theorem holo_row_code201_index004 :
    HoloNaturalRow directData (201 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 201 4 923 (sortPair 15 38) (-1)
  · change directData.holoMaps[201]!.pairNumbers[4]! = 923
    rw [holo_numbers_code201]
    decide
  · exact row_decode_of_list_query directData 923 (sortPair 15 38) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 38) 0 12 9 0 201
      masks015 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[201]!.signs[4]! = (-1)
    rw [holo_signs_code201]
    decide
  · exact Or.inr rfl

theorem holo_row_code201_index005 :
    HoloNaturalRow directData (201 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 201 5 656 (sortPair 10 41) (-1)
  · change directData.holoMaps[201]!.pairNumbers[5]! = 656
    rw [holo_numbers_code201]
    decide
  · exact row_decode_of_list_query directData 656 (sortPair 10 41) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 41) 12 12 5 0 201
      masks010 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[201]!.signs[5]! = (-1)
    rw [holo_signs_code201]
    decide
  · exact Or.inr rfl

theorem holo_row_code201_index006 :
    HoloNaturalRow directData (201 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 201 6 423 (sortPair 6 42) (-1)
  · change directData.holoMaps[201]!.pairNumbers[6]! = 423
    rw [holo_numbers_code201]
    decide
  · exact row_decode_of_list_query directData 423 (sortPair 6 42) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 42) 12 8 5 4 201
      masks006 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[201]!.signs[6]! = (-1)
    rw [holo_signs_code201]
    decide
  · exact Or.inr rfl

theorem holo_row_code201_index007 :
    HoloNaturalRow directData (201 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 201 7 2121 (sortPair 49 63) 1
  · change directData.holoMaps[201]!.pairNumbers[7]! = 2121
    rw [holo_numbers_code201]
    decide
  · exact row_decode_of_list_query directData 2121 (sortPair 49 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 49 63) 9 9 0 5 201
      masks049 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[201]!.signs[7]! = 1
    rw [holo_signs_code201]
    decide
  · exact Or.inl rfl

theorem holo_row_code201_index008 :
    HoloNaturalRow directData (201 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 201 8 2179 (sortPair 53 59) 1
  · change directData.holoMaps[201]!.pairNumbers[8]! = 2179
    rw [holo_numbers_code201]
    decide
  · exact row_decode_of_list_query directData 2179 (sortPair 53 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 53 59) 1 5 8 9 201
      masks053 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[201]!.signs[8]! = 1
    rw [holo_signs_code201]
    decide
  · exact Or.inl rfl

theorem holo_rows_code201 :
    ∀ i : Fin ((holoCoordinates directData).gram 201).dimension,
      HoloRowSound directData (201 : Fin 256) i := by
  apply holo_rows_of_natural directData 201 9 holo_dimension_code201
  intro j
  fin_cases j
  · exact holo_row_code201_index000
  · exact holo_row_code201_index001
  · exact holo_row_code201_index002
  · exact holo_row_code201_index003
  · exact holo_row_code201_index004
  · exact holo_row_code201_index005
  · exact holo_row_code201_index006
  · exact holo_row_code201_index007
  · exact holo_row_code201_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data
