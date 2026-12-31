/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/HoloCode101/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code101 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/HoloCode101/Rows000To008.holo_rows_code101
   digest: Exact holo_rows_code101 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes096Data.Code101Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code101_index000 :
    HoloNaturalRow directData (101 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 101 0 546 (sortPair 8 46) 1
  · change directData.holoMaps[101]!.pairNumbers[0]! = 546
    rw [holo_numbers_code101]
    decide
  · exact row_decode_of_list_query directData 546 (sortPair 8 46) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 8 46) 4 4 1 2 101
      masks008 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[101]!.signs[0]! = 1
    rw [holo_signs_code101]
    decide
  · exact Or.inl rfl

theorem holo_row_code101_index001 :
    HoloNaturalRow directData (101 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 101 1 1587 (sortPair 30 42) 1
  · change directData.holoMaps[101]!.pairNumbers[1]! = 1587
    rw [holo_numbers_code101]
    decide
  · exact row_decode_of_list_query directData 1587 (sortPair 30 42) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 30 42) 0 2 5 4 101
      masks030 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[101]!.signs[1]! = 1
    rw [holo_signs_code101]
    decide
  · exact Or.inl rfl

theorem holo_row_code101_index002 :
    HoloNaturalRow directData (101 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 101 2 1752 (sortPair 35 37) 1
  · change directData.holoMaps[101]!.pairNumbers[2]! = 1752
    rw [holo_numbers_code101]
    decide
  · exact row_decode_of_list_query directData 1752 (sortPair 35 37) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 35 37) 4 6 1 0 101
      masks035 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[101]!.signs[2]! = 1
    rw [holo_signs_code101]
    decide
  · exact Or.inl rfl

theorem holo_row_code101_index003 :
    HoloNaturalRow directData (101 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 101 3 1726 (sortPair 34 43) (-1)
  · change directData.holoMaps[101]!.pairNumbers[3]! = 1726
    rw [holo_numbers_code101]
    decide
  · exact row_decode_of_list_query directData 1726 (sortPair 34 43) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 34 43) 4 2 1 4 101
      masks034 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[101]!.signs[3]! = (-1)
    rw [holo_signs_code101]
    decide
  · exact Or.inr rfl

theorem holo_row_code101_index004 :
    HoloNaturalRow directData (101 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 101 4 1787 (sortPair 36 41) (-1)
  · change directData.holoMaps[101]!.pairNumbers[4]! = 1787
    rw [holo_numbers_code101]
    decide
  · exact row_decode_of_list_query directData 1787 (sortPair 36 41) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 36 41) 0 6 5 0 101
      masks036 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[101]!.signs[4]! = (-1)
    rw [holo_signs_code101]
    decide
  · exact Or.inr rfl

theorem holo_row_code101_index005 :
    HoloNaturalRow directData (101 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 101 5 1514 (sortPair 28 44) (-1)
  · change directData.holoMaps[101]!.pairNumbers[5]! = 1514
    rw [holo_numbers_code101]
    decide
  · exact row_decode_of_list_query directData 1514 (sortPair 28 44) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 28 44) 6 6 3 0 101
      masks028 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[101]!.signs[5]! = (-1)
    rw [holo_signs_code101]
    decide
  · exact Or.inr rfl

theorem holo_row_code101_index006 :
    HoloNaturalRow directData (101 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 101 6 1221 (sortPair 21 45) (-1)
  · change directData.holoMaps[101]!.pairNumbers[6]! = 1221
    rw [holo_numbers_code101]
    decide
  · exact row_decode_of_list_query directData 1221 (sortPair 21 45) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 21 45) 6 4 3 2 101
      masks021 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[101]!.signs[6]! = (-1)
    rw [holo_signs_code101]
    decide
  · exact Or.inr rfl

theorem holo_row_code101_index007 :
    HoloNaturalRow directData (101 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 101 7 2172 (sortPair 52 66) 1
  · change directData.holoMaps[101]!.pairNumbers[7]! = 2172
    rw [holo_numbers_code101]
    decide
  · exact row_decode_of_list_query directData 2172 (sortPair 52 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 52 66) 5 5 0 3 101
      masks052 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[101]!.signs[7]! = 1
    rw [holo_signs_code101]
    decide
  · exact Or.inl rfl

theorem holo_row_code101_index008 :
    HoloNaturalRow directData (101 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 101 8 2218 (sortPair 56 62) 1
  · change directData.holoMaps[101]!.pairNumbers[8]! = 2218
    rw [holo_numbers_code101]
    decide
  · exact row_decode_of_list_query directData 2218 (sortPair 56 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 56 62) 1 3 4 5 101
      masks056 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[101]!.signs[8]! = 1
    rw [holo_signs_code101]
    decide
  · exact Or.inl rfl

theorem holo_rows_code101 :
    ∀ i : Fin ((holoCoordinates directData).gram 101).dimension,
      HoloRowSound directData (101 : Fin 256) i := by
  apply holo_rows_of_natural directData 101 9 holo_dimension_code101
  intro j
  fin_cases j
  · exact holo_row_code101_index000
  · exact holo_row_code101_index001
  · exact holo_row_code101_index002
  · exact holo_row_code101_index003
  · exact holo_row_code101_index004
  · exact holo_row_code101_index005
  · exact holo_row_code101_index006
  · exact holo_row_code101_index007
  · exact holo_row_code101_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data
