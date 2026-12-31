/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/HoloCode099/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code099 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/HoloCode099/Rows000To008.holo_rows_code099
   digest: Exact holo_rows_code099 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes096Data.Code099Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code099_index000 :
    HoloNaturalRow directData (99 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 99 0 771 (sortPair 12 45) 1
  · change directData.holoMaps[99]!.pairNumbers[0]! = 771
    rw [holo_numbers_code099]
    decide
  · exact row_decode_of_list_query directData 771 (sortPair 12 45) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 12 45) 0 4 3 2 99
      masks012 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[99]!.signs[0]! = 1
    rw [holo_signs_code099]
    decide
  · exact Or.inl rfl

theorem holo_row_code099_index001 :
    HoloNaturalRow directData (99 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 99 1 1308 (sortPair 23 43) 1
  · change directData.holoMaps[99]!.pairNumbers[1]! = 1308
    rw [holo_numbers_code099]
    decide
  · exact row_decode_of_list_query directData 1308 (sortPair 23 43) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 23 43) 2 2 1 4 99
      masks023 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[99]!.signs[1]! = 1
    rw [holo_signs_code099]
    decide
  · exact Or.inl rfl

theorem holo_row_code099_index002 :
    HoloNaturalRow directData (99 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 99 2 1545 (sortPair 29 37) 1
  · change directData.holoMaps[99]!.pairNumbers[2]! = 1545
    rw [holo_numbers_code099]
    decide
  · exact row_decode_of_list_query directData 1545 (sortPair 29 37) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 29 37) 2 6 1 0 99
      masks029 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[99]!.signs[2]! = 1
    rw [holo_signs_code099]
    decide
  · exact Or.inl rfl

theorem holo_row_code099_index003 :
    HoloNaturalRow directData (99 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 99 3 1511 (sortPair 28 41) (-1)
  · change directData.holoMaps[99]!.pairNumbers[3]! = 1511
    rw [holo_numbers_code099]
    decide
  · exact row_decode_of_list_query directData 1511 (sortPair 28 41) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 28 41) 6 6 5 0 99
      masks028 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[99]!.signs[3]! = (-1)
    rw [holo_signs_code099]
    decide
  · exact Or.inr rfl

theorem holo_row_code099_index004 :
    HoloNaturalRow directData (99 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 99 4 1473 (sortPair 27 42) (-1)
  · change directData.holoMaps[99]!.pairNumbers[4]! = 1473
    rw [holo_numbers_code099]
    decide
  · exact row_decode_of_list_query directData 1473 (sortPair 27 42) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 27 42) 6 2 5 4 99
      masks027 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[99]!.signs[4]! = (-1)
    rw [holo_signs_code099]
    decide
  · exact Or.inr rfl

theorem holo_row_code099_index005 :
    HoloNaturalRow directData (99 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 99 5 1267 (sortPair 22 46) (-1)
  · change directData.holoMaps[99]!.pairNumbers[5]! = 1267
    rw [holo_numbers_code099]
    decide
  · exact row_decode_of_list_query directData 1267 (sortPair 22 46) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 22 46) 2 4 1 2 99
      masks022 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[99]!.signs[5]! = (-1)
    rw [holo_signs_code099]
    decide
  · exact Or.inr rfl

theorem holo_row_code099_index006 :
    HoloNaturalRow directData (99 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 99 6 1790 (sortPair 36 44) (-1)
  · change directData.holoMaps[99]!.pairNumbers[6]! = 1790
    rw [holo_numbers_code099]
    decide
  · exact row_decode_of_list_query directData 1790 (sortPair 36 44) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 36 44) 0 6 3 0 99
      masks036 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[99]!.signs[6]! = (-1)
    rw [holo_signs_code099]
    decide
  · exact Or.inr rfl

theorem holo_row_code099_index007 :
    HoloNaturalRow directData (99 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 99 7 2185 (sortPair 53 65) 1
  · change directData.holoMaps[99]!.pairNumbers[7]! = 2185
    rw [holo_numbers_code099]
    decide
  · exact row_decode_of_list_query directData 2185 (sortPair 53 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 53 65) 1 5 2 3 99
      masks053 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[99]!.signs[7]! = 1
    rw [holo_signs_code099]
    decide
  · exact Or.inl rfl

theorem holo_row_code099_index008 :
    HoloNaturalRow directData (99 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 99 8 2208 (sortPair 55 63) 1
  · change directData.holoMaps[99]!.pairNumbers[8]! = 2208
    rw [holo_numbers_code099]
    decide
  · exact row_decode_of_list_query directData 2208 (sortPair 55 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 55 63) 3 3 0 5 99
      masks055 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[99]!.signs[8]! = 1
    rw [holo_signs_code099]
    decide
  · exact Or.inl rfl

theorem holo_rows_code099 :
    ∀ i : Fin ((holoCoordinates directData).gram 99).dimension,
      HoloRowSound directData (99 : Fin 256) i := by
  apply holo_rows_of_natural directData 99 9 holo_dimension_code099
  intro j
  fin_cases j
  · exact holo_row_code099_index000
  · exact holo_row_code099_index001
  · exact holo_row_code099_index002
  · exact holo_row_code099_index003
  · exact holo_row_code099_index004
  · exact holo_row_code099_index005
  · exact holo_row_code099_index006
  · exact holo_row_code099_index007
  · exact holo_row_code099_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data
