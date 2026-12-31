/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/HoloCode108/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code108 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/HoloCode108/Rows000To008.holo_rows_code108
   digest: Exact holo_rows_code108 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes096Data.Code108Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code108_index000 :
    HoloNaturalRow directData (108 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 108 0 101 (sortPair 1 35) 1
  · change directData.holoMaps[108]!.pairNumbers[0]! = 101
    rw [holo_numbers_code108]
    decide
  · exact row_decode_of_list_query directData 101 (sortPair 1 35) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 35) 8 0 4 6 108
      masks001 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[108]!.signs[0]! = 1
    rw [holo_signs_code108]
    decide
  · exact Or.inl rfl

theorem holo_row_code108_index001 :
    HoloNaturalRow directData (108 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 108 1 531 (sortPair 8 31) 1
  · change directData.holoMaps[108]!.pairNumbers[1]! = 531
    rw [holo_numbers_code108]
    decide
  · exact row_decode_of_list_query directData 531 (sortPair 8 31) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 8 31) 4 4 8 2 108
      masks008 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[108]!.signs[1]! = 1
    rw [holo_signs_code108]
    decide
  · exact Or.inl rfl

theorem holo_row_code108_index002 :
    HoloNaturalRow directData (108 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 108 2 588 (sortPair 9 30) 1
  · change directData.holoMaps[108]!.pairNumbers[2]! = 588
    rw [holo_numbers_code108]
    decide
  · exact row_decode_of_list_query directData 588 (sortPair 9 30) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 9 30) 12 4 0 2 108
      masks009 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[108]!.signs[2]! = 1
    rw [holo_signs_code108]
    decide
  · exact Or.inl rfl

theorem holo_row_code108_index003 :
    HoloNaturalRow directData (108 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 108 3 648 (sortPair 10 33) 1
  · change directData.holoMaps[108]!.pairNumbers[3]! = 648
    rw [holo_numbers_code108]
    decide
  · exact row_decode_of_list_query directData 648 (sortPair 10 33) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 33) 12 12 0 10 108
      masks010 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[108]!.signs[3]! = 1
    rw [holo_signs_code108]
    decide
  · exact Or.inl rfl

theorem holo_row_code108_index004 :
    HoloNaturalRow directData (108 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 108 4 703 (sortPair 11 32) 1
  · change directData.holoMaps[108]!.pairNumbers[4]! = 703
    rw [holo_numbers_code108]
    decide
  · exact row_decode_of_list_query directData 703 (sortPair 11 32) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 32) 4 12 8 10 108
      masks011 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[108]!.signs[4]! = 1
    rw [holo_signs_code108]
    decide
  · exact Or.inl rfl

theorem holo_row_code108_index005 :
    HoloNaturalRow directData (108 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 108 5 356 (sortPair 5 36) (-1)
  · change directData.holoMaps[108]!.pairNumbers[5]! = 356
    rw [holo_numbers_code108]
    decide
  · exact row_decode_of_list_query directData 356 (sortPair 5 36) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 36) 12 0 0 6 108
      masks005 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[108]!.signs[5]! = (-1)
    rw [holo_signs_code108]
    decide
  · exact Or.inr rfl

theorem holo_row_code108_index006 :
    HoloNaturalRow directData (108 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 108 6 814 (sortPair 13 34) (-1)
  · change directData.holoMaps[108]!.pairNumbers[6]! = 814
    rw [holo_numbers_code108]
    decide
  · exact row_decode_of_list_query directData 814 (sortPair 13 34) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 13 34) 8 4 4 2 108
      masks013 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[108]!.signs[6]! = (-1)
    rw [holo_signs_code108]
    decide
  · exact Or.inr rfl

theorem holo_row_code108_index007 :
    HoloNaturalRow directData (108 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 108 7 1200 (sortPair 21 24) (-1)
  · change directData.holoMaps[108]!.pairNumbers[7]! = 1200
    rw [holo_numbers_code108]
    decide
  · exact row_decode_of_list_query directData 1200 (sortPair 21 24) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 21 24) 6 4 10 2 108
      masks021 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[108]!.signs[7]! = (-1)
    rw [holo_signs_code108]
    decide
  · exact Or.inr rfl

theorem holo_row_code108_index008 :
    HoloNaturalRow directData (108 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 108 8 1014 (sortPair 17 28) (-1)
  · change directData.holoMaps[108]!.pairNumbers[8]! = 1014
    rw [holo_numbers_code108]
    decide
  · exact row_decode_of_list_query directData 1014 (sortPair 17 28) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 17 28) 10 0 6 6 108
      masks017 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[108]!.signs[8]! = (-1)
    rw [holo_signs_code108]
    decide
  · exact Or.inr rfl

theorem holo_rows_code108 :
    ∀ i : Fin ((holoCoordinates directData).gram 108).dimension,
      HoloRowSound directData (108 : Fin 256) i := by
  apply holo_rows_of_natural directData 108 9 holo_dimension_code108
  intro j
  fin_cases j
  · exact holo_row_code108_index000
  · exact holo_row_code108_index001
  · exact holo_row_code108_index002
  · exact holo_row_code108_index003
  · exact holo_row_code108_index004
  · exact holo_row_code108_index005
  · exact holo_row_code108_index006
  · exact holo_row_code108_index007
  · exact holo_row_code108_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data
